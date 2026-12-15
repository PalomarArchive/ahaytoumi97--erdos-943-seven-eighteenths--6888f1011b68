/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 Adam Haytoumi.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Erdos943SevenEighteenths.Proof
public import Erdos943SevenEighteenths.Wigert
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Data.Finset.NatDivisors
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Erdős Problem 943 from the truncated Vojta inequality

*References:*
- [erdosproblems.com/943](https://www.erdosproblems.com/943)
- [Vo98] Vojta, P., *A more general abc conjecture*. Internat. Math. Res. Notices 1998,
  no. 21, 1103–1116.
- [hexagon:2612.01710] *Sums of two powerful numbers and canonical heights of rational maps*.
  Preprint, [hexagonmath.org/pdf/2612.01710v1](https://hexagonmath.org/pdf/2612.01710v1).
  The preprint is labelled as primarily AI-generated.

Let $r(n) = 1_A \ast 1_A(n)$ for the set $A$ of powerful numbers. This file proves the
statement of `Erdos943.erdos_943`, $r(n) \le n^{o(1)}$, from a hypothesis: the truncated Vojta
inequality for $(\mathbb{P}^1)^k$ marked at $0, 1, \infty$. This is Conjecture 2.3 of [Vo98]
for this variety. It is open. The argument follows the proof of Theorem A of
[hexagon:2612.01710]. This file does not prove Erdős Problem 943.

**The hypotheses.** `TruncatedVojta`: for all $k$ and $\eta > 0$ there are $C$ and a nonzero
polynomial $P$ such that
$(1 - \eta) \sum_j \log m_j \le \log \operatorname{rad}(\prod_j x_j (m_j - x_j) m_j) + C$
for all $t_j = x_j / m_j \in (0, 1)$ in lowest terms with $P(t) \ne 0$. `TruncatedVojtaWith C b`
is the case $k = 8 \ell$, $\eta = 1 / (4 \ell)$, with constant $C(\ell)$ and a bound $b(\ell)$
for the degree of $P$ in each variable.

**The primitive reduction.** `PrimitiveBound` says that there are $\ll_\varepsilon m^\varepsilon$
primitive pairs for every $\varepsilon > 0$. With the reduction of `Proof.lean` it gives
$r(n) \ll_\varepsilon n^{\varepsilon}$ (`sumRep_le_rpow_of_primitiveBound`) and the statement of
`erdos_943` (`erdos_943_of_primitiveBound`).

**The conditional proof.**

1. A solution of $x_1^2 y_1^3 + x_2^2 y_2^3 = n$ gives the point $t = x_1^2 y_1^3 / n$. Let $W$
   be the part of $y_1 y_2$ coprime to $n$ (`coprimePart`). The primes of contact of $t$
   divide $n E$ with $4 E^2 W \le \operatorname{den}(t)^2$
   (`exists_contact_of_sq_mul_cube_add_eq`).
2. If $(1 + \eta k) \log n + C < (k / 2) \log X$, then at most $b$ solutions have $W > X$
   (`card_paramReps_filter_lt_coprimePart_le`). Otherwise
   `MvPolynomial.eq_zero_of_eval_zero_at_prod_finset` gives $k$ solutions outside the zero set
   of $P$, and the inequality fails for them.
3. At most $d(n)^2 X (1 + \log X)$ pairs $(y_1, y_2)$ have $W \le X$
   (`card_le_card_divisors_sq_mul_of_coprimePart_le`, `card_filter_mul_le`).
4. With $k = 8 \ell$, $\eta = 1 / (4 \ell)$ and $X = \lceil m^{1/\ell} \rceil$ this gives
   `PrimitiveBound` (`primitiveBound_of_truncatedVojta`). Hence the statement of `erdos_943`
   holds under `TruncatedVojta` (`erdos_943_of_truncatedVojta`).

**The rate.** Each pair with $W \le X$ has at most $6 D d(n)^2$ solutions, where $D$ bounds
$d(u)$ for $u \le X$ (`card_quadReps_cube_le_of_coprimePart_le`). So
$r(n) \le 2 + b + 6 D d(n)^4 X (1 + \log X)$ (`sumRep_le_of_truncatedVojtaWith`). If
$C(\ell) \le e^{A \ell}$ and $\log b(\ell) \le e^{A \ell}$ for all large $\ell$, then
$r(n) \le n^{(A + 4 \log 2 + \delta) / \log \log n}$ for all large $n$
(`sumRep_le_rpow_div_log_log_of_truncatedVojtaWith`). The proof bounds $d(n)^4$ by Wigert's
bound (`Wigert.lean`). The $o(1)$ form is `exists_isLittleO_sumRep_le_of_truncatedVojtaWith`.
This growth condition on $C$ and $b$ is our own. It is not in [Vo98] or in
[hexagon:2612.01710].
-/

@[expose] public section

open AdditiveCombinatorics Nat Filter Finset Asymptotics

namespace Erdos943

/-- The open core of Erdős Problem 943: for every $\varepsilon > 0$ there are
$\ll_\varepsilon m^{\varepsilon}$ primitive pairs. This is a hypothesis, not a theorem of
this repository. -/
def PrimitiveBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ m : ℕ, (#(primitiveActivePairs m) : ℝ) ≤ C * (m : ℝ) ^ ε

/-- `PrimitiveBound` gives: only $n^{o(1)}$ pairs $(y_1, y_2)$ are active. -/
lemma card_activePairs_le_of_primitiveBound (h : PrimitiveBound) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, (#(activePairs n) : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC⟩ := h _ (half_pos hε)
  simpa using
    card_activePairs_le_of_card_primitiveActivePairs_le (half_pos hε).le hC (half_pos hε)

/-- `PrimitiveBound` and the divisor bound `sum_card_quadReps_le` give
$r(n) \ll_\varepsilon n^{\varepsilon}$. -/
theorem sumRep_le_rpow_of_primitiveBound (h : PrimitiveBound) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, (sumRep {n | Powerful n} n : ℝ) ≤ C * (n : ℝ) ^ ε + 2 := by
  obtain ⟨C₁, hC₁⟩ := card_activePairs_le_of_primitiveBound h (half_pos hε)
  obtain ⟨C₂, hC₂0, hC₂⟩ := sum_card_quadReps_le (half_pos hε)
  refine ⟨max C₁ 0 * C₂, fun n => ?_⟩
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  calc (sumRep {n | Powerful n} n : ℝ) ≤ #(paramReps n) + 2 := by
        exact_mod_cast sumRep_le_card_paramReps_add_two n
    _ ≤ #(activePairs n) * (C₂ * (n : ℝ) ^ (ε / 2)) + 2 := by
        rw [card_paramReps_eq_sum_activePairs]
        push_cast
        gcongr
        exact hC₂ n _ (filter_subset _ _)
    _ ≤ (max C₁ 0 * (n : ℝ) ^ (ε / 2)) * (C₂ * (n : ℝ) ^ (ε / 2)) + 2 := by
        gcongr
        exact (hC₁ n).trans (by gcongr; exact le_max_left _ _)
    _ = max C₁ 0 * C₂ * (n : ℝ) ^ ε + 2 := by
        rw [show (n : ℝ) ^ ε = (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) by
          rw [← Real.rpow_add' hn (by positivity), add_halves]]
        ring

/-- A bound $f(n) \ll_\varepsilon n^{\varepsilon}$ for every $\varepsilon > 0$ gives
$f(n) \le n^{o(1)}$, with $o(n) = \log f(n) / \log n$ when $f(n) > 1$. -/
theorem exists_isLittleO_of_le_rpow (f : ℕ → ℝ)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, f n ≤ C * (n : ℝ) ^ ε + 2) :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n in atTop, f n ≤ (n : ℝ) ^ (o n) := by
  refine ⟨fun n => if f n ≤ 1 then 0 else Real.log (f n) / Real.log n, ?_, ?_⟩
  · rw [show (1 : ℕ → ℝ) = fun _ => 1 from rfl, isLittleO_one_iff, Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨C, hC⟩ := hf (δ / 4) (by positivity)
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (δ / 4)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (|C| + 2))
    refine ⟨max N 2, fun n hn => ?_⟩
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    have hlog : 0 < Real.log n := Real.log_pos (by linarith)
    have ht := hN n ((le_max_left _ _).trans hn)
    have hfn : f n ≤ (n : ℝ) ^ (δ / 2) := by
      have hsq : (n : ℝ) ^ (δ / 2) = (n : ℝ) ^ (δ / 4) * (n : ℝ) ^ (δ / 4) := by
        rw [← Real.rpow_add (by linarith)]
        ring_nf
      rw [hsq]
      nlinarith [hC n, le_abs_self C, abs_nonneg C,
        mul_nonneg (sub_nonneg.2 (le_abs_self C)) (show (0 : ℝ) ≤ (n : ℝ) ^ (δ / 4) by positivity)]
    simp only [Real.dist_eq, sub_zero]
    split_ifs with h
    · simpa using hδ
    · push Not at h
      have hpos : 0 ≤ Real.log (f n) / Real.log n :=
        div_nonneg (Real.log_nonneg h.le) hlog.le
      rw [abs_of_nonneg hpos, div_lt_iff₀ hlog]
      calc Real.log (f n) ≤ Real.log ((n : ℝ) ^ (δ / 2)) :=
            Real.log_le_log (by linarith) hfn
        _ = δ / 2 * Real.log n := Real.log_rpow (by linarith) _
        _ < δ * Real.log n := by nlinarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    split_ifs with h
    · simpa using h
    · push Not at h
      rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ (Real.log_pos (by linarith)).ne',
        Real.exp_log (by linarith)]

/-- **The primitive reduction.** `PrimitiveBound` implies the statement of
`Erdos943.erdos_943`. -/
theorem erdos_943_of_primitiveBound (h : PrimitiveBound) :
    ∃ (o : ℕ → ℝ), o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop, (sumRep {n | Powerful n} n) ≤ (n : ℝ)^(o n) :=
  exists_isLittleO_of_le_rpow _ fun _ hε => sumRep_le_rpow_of_primitiveBound h hε

/-! ### The truncated Vojta inequality -/

/-- The radical of $\prod_j x_j y_j m_j$ for rationals $t_j = x_j / m_j \in (0, 1)$ in lowest
terms, where $y_j = m_j - x_j$. Its primes are the primes at which some $t_j$ reduces to
$0$, $1$ or $\infty$. -/
noncomputable def contactRad {k : ℕ} (t : Fin k → ℚ) : ℝ :=
  ∏ p ∈ (∏ j, (t j).num.natAbs * ((t j).den - (t j).num.natAbs) * (t j).den).primeFactors,
    (p : ℝ)

/-- The truncated Vojta inequality on $(\mathbb{P}^1)^k$ marked at $0, 1, \infty$, for
rational points in $(0, 1)^k$. The exceptional set is the zero set of a nonzero polynomial.
This is a hypothesis, not a theorem of this file. -/
def TruncatedVojta : Prop :=
  ∀ k : ℕ, ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∃ P : MvPolynomial (Fin k) ℚ, P ≠ 0 ∧
    ∀ t : Fin k → ℚ, (∀ j, 0 < t j ∧ t j < 1) → MvPolynomial.eval t P ≠ 0 →
      (1 - η) * ∑ j, Real.log (t j).den ≤ Real.log (contactRad t) + C

/-- The same inequality for $k = 8 \ell$ and $\eta = 1 / (4 \ell)$, with the constant
$C(\ell)$ and with the bound $b(\ell)$ for the degree of the exceptional polynomial in each
variable. This is a hypothesis, not a theorem of this file. -/
def TruncatedVojtaWith (C : ℕ → ℝ) (b : ℕ → ℕ) : Prop :=
  ∀ ℓ : ℕ, 0 < ℓ → ∃ P : MvPolynomial (Fin (8 * ℓ)) ℚ, P ≠ 0 ∧ (∀ j, P.degreeOf j ≤ b ℓ) ∧
    ∀ t : Fin (8 * ℓ) → ℚ, (∀ j, 0 < t j ∧ t j < 1) → MvPolynomial.eval t P ≠ 0 →
      (1 - 1 / (4 * (ℓ : ℝ))) * ∑ j, Real.log (t j).den ≤ Real.log (contactRad t) + C ℓ

/-- The part $W$ of $y_1 y_2$ that is coprime to $m$, for squarefree $y_1, y_2$. -/
def coprimePart (m : ℕ) (y : ℕ × ℕ) : ℕ := y.1 / y.1.gcd m * (y.2 / y.2.gcd m)

/-- A common divisor $g$ of $x^2 y^3$ and $m$ divides $\gcd(x, g)^2 \gcd(y, m)^3$. -/
lemma dvd_gcd_sq_mul_gcd_cube {x y g m : ℕ} (hg : g ∣ x ^ 2 * y ^ 3) (hgm : g ∣ m) :
    g ∣ x.gcd g ^ 2 * y.gcd m ^ 3 := by
  have h₁ : g ∣ g.gcd (x ^ 2 * y ^ 3) := Nat.dvd_gcd dvd_rfl hg
  have h₂ : g.gcd (x ^ 2 * y ^ 3) ∣ g.gcd (x ^ 2) * g.gcd (y ^ 3) :=
    Nat.gcd_mul_right_dvd_mul_gcd _ _ _
  have h₃ : g.gcd (x ^ 2) ∣ x.gcd g ^ 2 := by
    rw [sq, sq, Nat.gcd_comm x g]
    exact Nat.gcd_mul_right_dvd_mul_gcd _ _ _
  have h₄ : g.gcd (y ^ 3) ∣ g.gcd y ^ 3 := by
    rw [show y ^ 3 = y * (y * y) by ring, show g.gcd y ^ 3 = g.gcd y * (g.gcd y * g.gcd y) by ring]
    exact (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans
      (Nat.mul_dvd_mul_left _ (Nat.gcd_mul_right_dvd_mul_gcd _ _ _))
  have h₅ : g.gcd y ∣ y.gcd m := by
    rw [Nat.gcd_comm]
    exact Nat.gcd_dvd_gcd_of_dvd_right _ hgm
  exact h₁.trans (h₂.trans (Nat.mul_dvd_mul h₃ (h₄.trans (pow_dvd_pow_of_dvd h₅ 3))))

/-- Write $x = d x'$ and $y = h u$ with $d, h \mid m$ and $g \mid d^2 h^3$. Then
$(x' u)^2 u \le x^2 y^3 / g$, and each prime $p \nmid m$ of $x^2 y^3 / g$ divides $x' u$. -/
lemma sq_mul_le_div_and_dvd {x' u d h g m : ℕ} (hd0 : 0 < d) (hh0 : 0 < h) (hg0 : 0 < g)
    (hdm : d ∣ m) (hhm : h ∣ m) (hgd : g ∣ d ^ 2 * h ^ 3) :
    (x' * u) ^ 2 * u ≤ (d * x') ^ 2 * (h * u) ^ 3 / g ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ m → p ∣ (d * x') ^ 2 * (h * u) ^ 3 / g → p ∣ x' * u := by
  obtain ⟨c, hc⟩ := hgd
  have hc0 : 0 < c := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    have : 0 < d ^ 2 * h ^ 3 := by positivity
    omega
  have ha : (d * x') ^ 2 * (h * u) ^ 3 = g * (x' ^ 2 * u ^ 3 * c) := by
    calc (d * x') ^ 2 * (h * u) ^ 3 = x' ^ 2 * u ^ 3 * (d ^ 2 * h ^ 3) := by ring
      _ = g * (x' ^ 2 * u ^ 3 * c) := by rw [hc]; ring
  rw [ha, Nat.mul_div_cancel_left _ hg0]
  refine ⟨?_, fun p hp hpm hdiv => ?_⟩
  · calc (x' * u) ^ 2 * u = x' ^ 2 * u ^ 3 * 1 := by ring
      _ ≤ x' ^ 2 * u ^ 3 * c := Nat.mul_le_mul_left _ hc0
  · rcases (Nat.Prime.dvd_mul hp).1 hdiv with h₁ | h₁
    · rcases (Nat.Prime.dvd_mul hp).1 h₁ with h₂ | h₂
      · exact (hp.dvd_of_dvd_pow h₂).mul_right _
      · exact (hp.dvd_of_dvd_pow h₂).mul_left _
    · exfalso
      have h₂ : p ∣ d ^ 2 * h ^ 3 := h₁.trans ⟨g, by rw [hc]; ring⟩
      rcases (Nat.Prime.dvd_mul hp).1 h₂ with h₃ | h₃
      · exact hpm ((hp.dvd_of_dvd_pow h₃).trans hdm)
      · exact hpm ((hp.dvd_of_dvd_pow h₃).trans hhm)

/-- The numerator and denominator of $x / m$ for coprime $x$ and $m > 0$. -/
lemma num_den_natCast_div {x m : ℕ} (hm : 0 < m) (h : x.Coprime m) :
    ((x : ℚ) / (m : ℚ)).num = x ∧ ((x : ℚ) / (m : ℚ)).den = m := by
  have h₁ := Rat.num_div_eq_of_coprime (a := (x : ℤ)) (b := (m : ℤ)) (by exact_mod_cast hm)
    (by simpa using h)
  have h₂ := Rat.den_div_eq_of_coprime (a := (x : ℤ)) (b := (m : ℤ)) (by exact_mod_cast hm)
    (by simpa using h)
  simp only [Int.cast_natCast] at h₁ h₂
  exact ⟨h₁, by exact_mod_cast h₂⟩

/-- A solution of $x_1^2 y_1^3 + x_2^2 y_2^3 = m$ with $y_1, y_2$ squarefree gives the
rational point $t = x_1^2 y_1^3 / m \in (0, 1)$. Every prime of contact of $t$ divides
$m E$, and $4 E^2 W \le \operatorname{den}(t)^2$ for the part $W$ of $y_1 y_2$ coprime
to $m$. -/
lemma exists_contact_of_sq_mul_cube_add_eq {m x₁ y₁ x₂ y₂ : ℕ} (hs₁ : Squarefree y₁)
    (hs₂ : Squarefree y₂) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (h : x₁ ^ 2 * y₁ ^ 3 + x₂ ^ 2 * y₂ ^ 3 = m) :
    ∃ (t : ℚ) (E : ℕ), 0 < t ∧ t < 1 ∧ t.den ∣ m ∧ 0 < E ∧
      (∀ p : ℕ, p.Prime → p ∣ t.num.natAbs * (t.den - t.num.natAbs) * t.den → p ∣ m * E) ∧
      4 * (E ^ 2 * coprimePart m (y₁, y₂)) ≤ t.den ^ 2 ∧
      t * m = ((x₁ ^ 2 * y₁ ^ 3 : ℕ) : ℚ) := by
  have hy₁ : 0 < y₁ := Nat.pos_of_ne_zero hs₁.ne_zero
  have hy₂ : 0 < y₂ := Nat.pos_of_ne_zero hs₂.ne_zero
  have ha0 : 0 < x₁ ^ 2 * y₁ ^ 3 := by positivity
  have hb0 : 0 < x₂ ^ 2 * y₂ ^ 3 := by positivity
  have hm : 0 < m := by omega
  obtain ⟨g, hg⟩ : ∃ g, g = (x₁ ^ 2 * y₁ ^ 3).gcd (x₂ ^ 2 * y₂ ^ 3) := ⟨_, rfl⟩
  have hg0 : 0 < g := hg ▸ Nat.gcd_pos_of_pos_left _ ha0
  have hga : g ∣ x₁ ^ 2 * y₁ ^ 3 := hg ▸ Nat.gcd_dvd_left _ _
  have hgb : g ∣ x₂ ^ 2 * y₂ ^ 3 := hg ▸ Nat.gcd_dvd_right _ _
  have hgm : g ∣ m := h ▸ dvd_add hga hgb
  obtain ⟨x, hx⟩ := id hga
  obtain ⟨z, hz⟩ := id hgb
  have hxg : x₁ ^ 2 * y₁ ^ 3 / g = x := Nat.div_eq_of_eq_mul_right hg0 hx
  have hzg : x₂ ^ 2 * y₂ ^ 3 / g = z := Nat.div_eq_of_eq_mul_right hg0 hz
  have hx0 : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hz0 : 0 < z := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hcop : x.Coprime z := by
    have := Nat.coprime_div_gcd_div_gcd (m := x₁ ^ 2 * y₁ ^ 3) (n := x₂ ^ 2 * y₂ ^ 3)
      (hg ▸ hg0)
    rwa [← hg, hxg, hzg] at this
  have hmm : m = g * (x + z) := by rw [← h, hx, hz]; ring
  obtain ⟨hnum, hden⟩ := num_den_natCast_div (by omega : 0 < x + z)
    (Nat.coprime_self_add_right.2 hcop)
  have hxz : ((x + z : ℕ) : ℚ) ≠ 0 := by positivity
  -- the two terms
  have hA := sq_mul_le_div_and_dvd (x' := x₁ / x₁.gcd g) (u := y₁ / y₁.gcd m)
    (Nat.gcd_pos_of_pos_left g hx₁) (Nat.gcd_pos_of_pos_left m hy₁) hg0
    ((Nat.gcd_dvd_right x₁ g).trans hgm) (Nat.gcd_dvd_right y₁ m)
    (dvd_gcd_sq_mul_gcd_cube hga hgm)
  have hB := sq_mul_le_div_and_dvd (x' := x₂ / x₂.gcd g) (u := y₂ / y₂.gcd m)
    (Nat.gcd_pos_of_pos_left g hx₂) (Nat.gcd_pos_of_pos_left m hy₂) hg0
    ((Nat.gcd_dvd_right x₂ g).trans hgm) (Nat.gcd_dvd_right y₂ m)
    (dvd_gcd_sq_mul_gcd_cube hgb hgm)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left x₁ g), Nat.mul_div_cancel' (Nat.gcd_dvd_left y₁ m),
    hxg] at hA
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left x₂ g), Nat.mul_div_cancel' (Nat.gcd_dvd_left y₂ m),
    hzg] at hB
  have hq₁ : 0 < x₁ / x₁.gcd g :=
    Nat.div_pos (Nat.gcd_le_left _ hx₁) (Nat.gcd_pos_of_pos_left _ hx₁)
  have hq₂ : 0 < x₂ / x₂.gcd g :=
    Nat.div_pos (Nat.gcd_le_left _ hx₂) (Nat.gcd_pos_of_pos_left _ hx₂)
  have hu₁ : 0 < y₁ / y₁.gcd m :=
    Nat.div_pos (Nat.gcd_le_left _ hy₁) (Nat.gcd_pos_of_pos_left _ hy₁)
  have hu₂ : 0 < y₂ / y₂.gcd m :=
    Nat.div_pos (Nat.gcd_le_left _ hy₂) (Nat.gcd_pos_of_pos_left _ hy₂)
  refine ⟨(x : ℚ) / ((x + z : ℕ) : ℚ),
    x₁ / x₁.gcd g * (y₁ / y₁.gcd m) * (x₂ / x₂.gcd g * (y₂ / y₂.gcd m)), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · exact div_pos (by exact_mod_cast hx0) (by exact_mod_cast (by omega : 0 < x + z))
  · rw [div_lt_one (by exact_mod_cast (by omega : 0 < x + z))]
    exact_mod_cast (by omega : x < x + z)
  · rw [hden, hmm]
    exact dvd_mul_left _ _
  · positivity
  · intro p hp hdiv
    rw [hden, hnum, Int.natAbs_natCast, Nat.add_sub_cancel_left] at hdiv
    by_cases hpm : p ∣ m
    · exact hpm.mul_right _
    rcases (Nat.Prime.dvd_mul hp).1 hdiv with h₁ | h₁
    · rcases (Nat.Prime.dvd_mul hp).1 h₁ with h₂ | h₂
      · exact ((hA.2 p hp hpm h₂).mul_right _).mul_left _
      · exact ((hB.2 p hp hpm h₂).mul_left _).mul_left _
    · exact absurd (h₁.trans ⟨g, by rw [hmm]; ring⟩) hpm
  · rw [hden]
    have h₁ := hA.1
    have h₂ := hB.1
    have h₃ : 4 * (x * z) ≤ (x + z) ^ 2 := by
      have : (4 * ((x : ℤ) * z)) ≤ ((x : ℤ) + z) ^ 2 := by nlinarith [sq_nonneg ((x : ℤ) - z)]
      exact_mod_cast this
    calc 4 * ((x₁ / x₁.gcd g * (y₁ / y₁.gcd m) * (x₂ / x₂.gcd g * (y₂ / y₂.gcd m))) ^ 2 *
          coprimePart m (y₁, y₂))
        = 4 * (((x₁ / x₁.gcd g * (y₁ / y₁.gcd m)) ^ 2 * (y₁ / y₁.gcd m)) *
            ((x₂ / x₂.gcd g * (y₂ / y₂.gcd m)) ^ 2 * (y₂ / y₂.gcd m))) := by
          simp only [coprimePart]
          ring
      _ ≤ 4 * (x * z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₂)
      _ ≤ (x + z) ^ 2 := h₃
  · rw [hmm, hx]
    push_cast
    field_simp

lemma contactRad_eq {k : ℕ} (t : Fin k → ℚ) : contactRad t =
    ((∏ p ∈ (∏ j, (t j).num.natAbs * ((t j).den - (t j).num.natAbs) * (t j).den).primeFactors,
      p : ℕ) : ℝ) := by
  simp [contactRad]

/-- If every prime of contact of $t_j$ divides $m E_j$ and $4 E_j^2 W_j \le
\operatorname{den}(t_j)^2$, then the radical of the contacts is at most
$m \prod_j \operatorname{den}(t_j) W_j^{-1/2}$. The primes of $m$ are counted once. -/
lemma log_contactRad_le {k m : ℕ} (hm : 0 < m) {t : Fin k → ℚ} {E W : Fin k → ℕ}
    (hE : ∀ j, 0 < E j) (hW : ∀ j, 0 < W j)
    (hp : ∀ j, ∀ p : ℕ, p.Prime →
      p ∣ (t j).num.natAbs * ((t j).den - (t j).num.natAbs) * (t j).den → p ∣ m * E j)
    (hEW : ∀ j, 4 * (E j ^ 2 * W j) ≤ (t j).den ^ 2) :
    Real.log (contactRad t) ≤
      Real.log m + ∑ j, (Real.log (t j).den - Real.log (W j) / 2) := by
  set N : ℕ := ∏ j, (t j).num.natAbs * ((t j).den - (t j).num.natAbs) * (t j).den with hN
  have hdvd : (∏ p ∈ N.primeFactors, p) ∣ m * ∏ j, E j := by
    refine prod_primes_dvd _ (fun p hp' => (Nat.prime_of_mem_primeFactors hp').prime)
      fun p hp' => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp'
    obtain ⟨j, -, hj⟩ :=
      (Prime.dvd_finsetProd_iff hpp.prime _).1 (Nat.dvd_of_mem_primeFactors hp')
    rcases (Nat.Prime.dvd_mul hpp).1 (hp j p hpp hj) with h | h
    · exact h.mul_right _
    · exact (h.trans (dvd_prod_of_mem _ (mem_univ j))).mul_left _
  have hpos : 0 < m * ∏ j, E j := Nat.mul_pos hm (prod_pos fun j _ => hE j)
  have hle := Nat.le_of_dvd hpos hdvd
  have hrad0 : 0 < ∏ p ∈ N.primeFactors, p :=
    prod_pos fun p hp' => (Nat.prime_of_mem_primeFactors hp').pos
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hE' : ∀ j ∈ (univ : Finset (Fin k)), (E j : ℝ) ≠ 0 := fun j _ => by
    have := hE j
    positivity
  rw [contactRad_eq]
  calc Real.log ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ)
      ≤ Real.log ((m * ∏ j, E j : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hrad0) (by exact_mod_cast hle)
    _ = Real.log m + ∑ j, Real.log (E j) := by
        push_cast
        rw [Real.log_mul hm' (prod_ne_zero_iff.2 hE'), Real.log_prod hE']
    _ ≤ Real.log m + ∑ j, (Real.log (t j).den - Real.log (W j) / 2) := by
        refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
        have hd : (0 : ℝ) < (t j).den := by exact_mod_cast (t j).den_pos
        have hEj : (0 : ℝ) < E j := by exact_mod_cast hE j
        have hWj : (0 : ℝ) < W j := by exact_mod_cast hW j
        have h₁ : (E j : ℝ) ^ 2 * W j ≤ ((t j).den : ℝ) ^ 2 := by
          have h := hEW j
          have h' : E j ^ 2 * W j ≤ (t j).den ^ 2 := by omega
          exact_mod_cast h'
        have h₂ := Real.log_le_log (by positivity) h₁
        rw [Real.log_mul (by positivity) hWj.ne', Real.log_pow, Real.log_pow] at h₂
        push_cast at h₂
        linarith

/-- **The counting step.** Assume the truncated inequality for $(\mathbb{P}^1)^k$ with
exceptional polynomial $P$ of degree at most $b$ in each variable. If
$(1 + \eta k) \log n + C < (k / 2) \log X$, then at most $b$ solutions of
$x_1^2 y_1^3 + x_2^2 y_2^3 = n$ have $W > X$. Otherwise the combinatorial Nullstellensatz
gives $k$ such solutions whose points $t_j$ lie outside the zero set of $P$, and the
inequality fails for them. -/
theorem card_paramReps_filter_lt_coprimePart_le {k : ℕ} {η C : ℝ} (hη : 0 ≤ η)
    {P : MvPolynomial (Fin k) ℚ} (hP : P ≠ 0)
    (hV : ∀ t : Fin k → ℚ, (∀ j, 0 < t j ∧ t j < 1) → MvPolynomial.eval t P ≠ 0 →
      (1 - η) * ∑ j, Real.log (t j).den ≤ Real.log (contactRad t) + C)
    {b : ℕ} (hb : ∀ j, P.degreeOf j ≤ b) {n X : ℕ} (hX : 0 < X)
    (hlog : (1 + η * k) * Real.log n + C < k / 2 * Real.log X) :
    #{p ∈ paramReps n | X < coprimePart n (p.1.2, p.2.2)} ≤ b := by
  classical
  by_contra hcon
  rw [not_le] at hcon
  set L := {p ∈ paramReps n | X < coprimePart n (p.1.2, p.2.2)} with hL
  have hex : ∀ p ∈ L, ∃ (t : ℚ) (E : ℕ), 0 < t ∧ t < 1 ∧ t.den ∣ n ∧ 0 < E ∧
      (∀ q : ℕ, q.Prime → q ∣ t.num.natAbs * (t.den - t.num.natAbs) * t.den → q ∣ n * E) ∧
      4 * (E ^ 2 * coprimePart n (p.1.2, p.2.2)) ≤ t.den ^ 2 ∧
      t * n = ((p.1.1 ^ 2 * p.1.2 ^ 3 : ℕ) : ℚ) := by
    intro p hp
    obtain ⟨hx₁, hx₂, hs₁, hs₂, h⟩ := mem_paramReps.1 (mem_filter.1 hp).1
    exact exists_contact_of_sq_mul_cube_add_eq hs₁ hs₂ hx₁ hx₂ h
  choose! t E ht0 ht1 hden hE0 hprime hEW htm using hex
  have hinj : Set.InjOn t L := by
    intro p hp q hq htt
    obtain ⟨hx₁, hx₂, hs₁, hs₂, h⟩ := mem_paramReps.1 (mem_filter.1 (mem_coe.1 hp)).1
    obtain ⟨-, -, hr₁, hr₂, h'⟩ := mem_paramReps.1 (mem_filter.1 (mem_coe.1 hq)).1
    have e₁ : p.1.1 ^ 2 * p.1.2 ^ 3 = q.1.1 ^ 2 * q.1.2 ^ 3 := by
      have h₁ := htm p hp
      have h₂ := htm q hq
      rw [htt, h₂] at h₁
      exact_mod_cast h₁.symm
    have e₂ : p.2.1 ^ 2 * p.2.2 ^ 3 = q.2.1 ^ 2 * q.2.2 ^ 3 := by omega
    obtain ⟨a₁, a₂⟩ := sq_mul_cube_inj hs₁ hr₁ hx₁.ne' e₁
    obtain ⟨a₃, a₄⟩ := sq_mul_cube_inj hs₂ hr₂ hx₂.ne' e₂
    exact Prod.ext (Prod.ext a₁ a₂) (Prod.ext a₃ a₄)
  have hcard : b < #(L.image t) := by rwa [Finset.card_image_of_injOn hinj]
  obtain ⟨x, hxU, hxP⟩ : ∃ x : Fin k → ℚ, (∀ i, x i ∈ L.image t) ∧
      MvPolynomial.eval x P ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hP (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P (fun _ => L.image t)
      (fun i => (hb i).trans_lt hcard) hno)
  choose pp hpp hpt using fun i => mem_image.1 (hxU i)
  obtain rfl : x = fun j => t (pp j) := funext fun j => (hpt j).symm
  have hn : 0 < n := by
    obtain ⟨p, hp⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hcon)
    obtain ⟨hx₁, -, hs₁, -, h⟩ := mem_paramReps.1 (mem_filter.1 hp).1
    have hy₁ : 0 < p.1.2 := Nat.pos_of_ne_zero hs₁.ne_zero
    have h₃ : 0 < p.1.1 ^ 2 * p.1.2 ^ 3 := by positivity
    omega
  have hWX : ∀ j, X < coprimePart n ((pp j).1.2, (pp j).2.2) := fun j =>
    (mem_filter.1 (hpp j)).2
  have key := hV _ (fun j => ⟨ht0 _ (hpp j), ht1 _ (hpp j)⟩) hxP
  have hU := log_contactRad_le hn (t := fun j => t (pp j)) (E := fun j => E (pp j))
    (W := fun j => coprimePart n ((pp j).1.2, (pp j).2.2)) (fun j => hE0 _ (hpp j))
    (fun j => hX.trans (hWX j)) (fun j => hprime _ (hpp j)) (fun j => hEW _ (hpp j))
  have hS₁ : ∑ j, Real.log (t (pp j)).den ≤ k * Real.log n := by
    calc ∑ j, Real.log (t (pp j)).den ≤ ∑ _j : Fin k, Real.log n := by
          refine sum_le_sum fun j _ => Real.log_le_log ?_ ?_
          · exact_mod_cast (t (pp j)).den_pos
          · exact_mod_cast Nat.le_of_dvd hn (hden _ (hpp j))
      _ = k * Real.log n := by simp
  have hS₂ : k * Real.log X ≤
      ∑ j, Real.log (coprimePart n ((pp j).1.2, (pp j).2.2)) := by
    calc k * Real.log X = ∑ _j : Fin k, Real.log X := by simp
      _ ≤ ∑ j, Real.log (coprimePart n ((pp j).1.2, (pp j).2.2)) := by
          refine sum_le_sum fun j _ => Real.log_le_log (by exact_mod_cast hX) ?_
          exact_mod_cast (hWX j).le
  rw [sum_sub_distrib, ← sum_div] at hU
  have h₁ := mul_le_mul_of_nonneg_left hS₁ hη
  nlinarith [key, hU, hS₁, hS₂, h₁]

/-- The counting step for primitive pairs: at most $b$ primitive pairs of $m$ have
$W > X$. -/
theorem card_filter_lt_coprimePart_le {k : ℕ} {η C : ℝ} (hη : 0 ≤ η)
    {P : MvPolynomial (Fin k) ℚ} (hP : P ≠ 0)
    (hV : ∀ t : Fin k → ℚ, (∀ j, 0 < t j ∧ t j < 1) → MvPolynomial.eval t P ≠ 0 →
      (1 - η) * ∑ j, Real.log (t j).den ≤ Real.log (contactRad t) + C)
    {b : ℕ} (hb : ∀ j, P.degreeOf j ≤ b) {m X : ℕ} (hX : 0 < X)
    (hlog : (1 + η * k) * Real.log m + C < k / 2 * Real.log X) :
    #{y ∈ primitiveActivePairs m | X < coprimePart m y} ≤ b := by
  classical
  refine le_trans ?_ (card_paramReps_filter_lt_coprimePart_le hη hP hV hb hX hlog)
  have hex : ∀ y ∈ primitiveActivePairs m, ∃ x₁ x₂ : ℕ, 0 < x₁ ∧ 0 < x₂ ∧
      x₁ ^ 2 * y.1 ^ 3 + x₂ ^ 2 * y.2 ^ 3 = m := fun y hy => by
    obtain ⟨-, -, -, x₁, x₂, hx₁, hx₂, -, h⟩ := mem_primitiveActivePairs.1 hy
    exact ⟨x₁, x₂, hx₁, hx₂, h⟩
  choose! x₁ x₂ hx₁ hx₂ hsum using hex
  refine card_le_card_of_injOn (fun y : ℕ × ℕ => ((x₁ y, y.1), (x₂ y, y.2))) ?_ ?_
  · intro y hy
    obtain ⟨hy, hW⟩ := mem_filter.1 (mem_coe.1 hy)
    obtain ⟨hs₁, hs₂, -⟩ := mem_primitiveActivePairs.1 hy
    exact mem_coe.2 (mem_filter.2
      ⟨mem_paramReps.2 ⟨hx₁ y hy, hx₂ y hy, hs₁, hs₂, hsum y hy⟩, hW⟩)
  · intro y _ z _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.2 h.2.2

/-- There are at most $X (1 + \log X)$ pairs $(u, v)$ of positive integers with
$u v \le X$. -/
lemma card_filter_mul_le (X : ℕ) :
    (#{p ∈ Icc 1 X ×ˢ Icc 1 X | p.1 * p.2 ≤ X} : ℝ) ≤ X * (1 + Real.log X) := by
  classical
  have h₁ : #{p ∈ Icc 1 X ×ˢ Icc 1 X | p.1 * p.2 ≤ X} ≤ ∑ u ∈ Icc 1 X, X / u := by
    calc #{p ∈ Icc 1 X ×ˢ Icc 1 X | p.1 * p.2 ≤ X}
        ≤ #((Icc 1 X).biUnion fun u => (Icc 1 (X / u)).image fun v => (u, v)) := by
          refine card_le_card ?_
          rintro ⟨u, v⟩ hp
          simp only [mem_filter, mem_product, mem_Icc] at hp
          refine mem_biUnion.2 ⟨u, mem_Icc.2 hp.1.1, mem_image.2 ⟨v, mem_Icc.2 ⟨hp.1.2.1, ?_⟩, rfl⟩⟩
          rw [Nat.le_div_iff_mul_le hp.1.1.1, mul_comm]
          exact hp.2
      _ ≤ ∑ u ∈ Icc 1 X, #((Icc 1 (X / u)).image fun v => (u, v)) := card_biUnion_le
      _ ≤ ∑ u ∈ Icc 1 X, X / u := sum_le_sum fun u _ => card_image_le.trans (by simp)
  have h₂ : ((harmonic X : ℚ) : ℝ) = ∑ u ∈ Icc 1 X, ((u : ℝ))⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  calc (#{p ∈ Icc 1 X ×ˢ Icc 1 X | p.1 * p.2 ≤ X} : ℝ)
      ≤ ((∑ u ∈ Icc 1 X, X / u : ℕ) : ℝ) := by exact_mod_cast h₁
    _ ≤ ∑ u ∈ Icc 1 X, (X : ℝ) / u := by
        push_cast
        exact sum_le_sum fun u _ => Nat.cast_div_le
    _ = X * ∑ u ∈ Icc 1 X, ((u : ℝ))⁻¹ := by
        rw [mul_sum]
        exact sum_congr rfl fun u _ => div_eq_mul_inv _ _
    _ ≤ X * (1 + Real.log X) := by
        rw [← h₂]
        exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log X) X.cast_nonneg

/-- A pair $(y_1, y_2)$ with $W \le X$ is determined by $\gcd(y_1, m)$, $\gcd(y_2, m)$ and
the pair $(y_1 / \gcd(y_1, m), y_2 / \gcd(y_2, m))$, whose product is $W$. -/
lemma card_le_card_divisors_sq_mul_of_coprimePart_le {m X : ℕ} (hm : m ≠ 0)
    {T : Finset (ℕ × ℕ)} (hT : ∀ y ∈ T, 0 < y.1 ∧ 0 < y.2 ∧ coprimePart m y ≤ X) :
    #T ≤ #m.divisors ^ 2 * #{p ∈ Icc 1 X ×ˢ Icc 1 X | p.1 * p.2 ≤ X} := by
  classical
  rw [sq, ← card_product, ← card_product]
  refine card_le_card_of_injOn (fun y : ℕ × ℕ =>
    ((y.1.gcd m, y.2.gcd m), (y.1 / y.1.gcd m, y.2 / y.2.gcd m))) ?_ ?_
  · intro y hy
    obtain ⟨hy₁, hy₂, hW⟩ := hT y (mem_coe.1 hy)
    have hu : 0 < y.1 / y.1.gcd m :=
      Nat.div_pos (Nat.gcd_le_left _ hy₁) (Nat.gcd_pos_of_pos_left _ hy₁)
    have hv : 0 < y.2 / y.2.gcd m :=
      Nat.div_pos (Nat.gcd_le_left _ hy₂) (Nat.gcd_pos_of_pos_left _ hy₂)
    simp only [coprimePart] at hW
    simp only [coe_product, Set.mem_prod, mem_coe, Nat.mem_divisors, mem_filter, mem_product,
      mem_Icc]
    exact ⟨⟨⟨Nat.gcd_dvd_right _ _, hm⟩, Nat.gcd_dvd_right _ _, hm⟩,
      ⟨⟨hu, (Nat.le_mul_of_pos_right _ hv).trans hW⟩, hv,
        (Nat.le_mul_of_pos_left _ hu).trans hW⟩, hW⟩
  · intro y _ z _ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := heq
    refine Prod.ext ?_ ?_
    · calc y.1 = y.1.gcd m * (y.1 / y.1.gcd m) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_left y.1 m)).symm
        _ = z.1.gcd m * (z.1 / z.1.gcd m) := by rw [h₃, h₁]
        _ = z.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left z.1 m)
    · calc y.2 = y.2.gcd m * (y.2 / y.2.gcd m) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_left y.2 m)).symm
        _ = z.2.gcd m * (z.2 / z.2.gcd m) := by rw [h₄, h₂]
        _ = z.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left z.2 m)

/-- The primitive pairs of $m$ with $W \le X$. -/
lemma card_filter_coprimePart_le (m X : ℕ) :
    #{y ∈ primitiveActivePairs m | coprimePart m y ≤ X} ≤
      #m.divisors ^ 2 * #{p ∈ Icc 1 X ×ˢ Icc 1 X | p.1 * p.2 ≤ X} := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [primitiveActivePairs, activePairs, cubePairs]
  refine card_le_card_divisors_sq_mul_of_coprimePart_le hm.ne' fun y hy => ?_
  obtain ⟨hy, hW⟩ := mem_filter.1 hy
  obtain ⟨hs₁, hs₂, -⟩ := mem_primitiveActivePairs.1 hy
  exact ⟨Nat.pos_of_ne_zero hs₁.ne_zero, Nat.pos_of_ne_zero hs₂.ne_zero, hW⟩

/-- Under the hypotheses of the counting step, $m$ has at most
$b + d(m)^2 X (1 + \log X)$ primitive pairs. -/
theorem card_primitiveActivePairs_le_of_vojta {k : ℕ} {η C : ℝ} (hη : 0 ≤ η)
    {P : MvPolynomial (Fin k) ℚ} (hP : P ≠ 0)
    (hV : ∀ t : Fin k → ℚ, (∀ j, 0 < t j ∧ t j < 1) → MvPolynomial.eval t P ≠ 0 →
      (1 - η) * ∑ j, Real.log (t j).den ≤ Real.log (contactRad t) + C)
    {b : ℕ} (hb : ∀ j, P.degreeOf j ≤ b) {m X : ℕ} (hX : 0 < X)
    (hlog : (1 + η * k) * Real.log m + C < k / 2 * Real.log X) :
    (#(primitiveActivePairs m) : ℝ) ≤
      b + (#m.divisors : ℝ) ^ 2 * (X * (1 + Real.log X)) := by
  classical
  have h₁ : (#{y ∈ primitiveActivePairs m | X < coprimePart m y} : ℝ) ≤ b := by
    exact_mod_cast card_filter_lt_coprimePart_le hη hP hV hb hX hlog
  have h₂ : (#{y ∈ primitiveActivePairs m | coprimePart m y ≤ X} : ℝ) ≤
      (#m.divisors : ℝ) ^ 2 * #{p ∈ Icc 1 X ×ˢ Icc 1 X | p.1 * p.2 ≤ X} := by
    exact_mod_cast card_filter_coprimePart_le m X
  have h₃ := card_filter_mul_le X
  have hsplit : (#(primitiveActivePairs m) : ℝ) =
      #{y ∈ primitiveActivePairs m | coprimePart m y ≤ X} +
        #{y ∈ primitiveActivePairs m | X < coprimePart m y} := by
    rw [← card_filter_add_card_filter_not (s := primitiveActivePairs m)
      (p := fun y => coprimePart m y ≤ X)]
    simp only [not_le]
    push_cast
    rfl
  rw [hsplit]
  have h₄ : (#m.divisors : ℝ) ^ 2 * #{p ∈ Icc 1 X ×ˢ Icc 1 X | p.1 * p.2 ≤ X} ≤
      (#m.divisors : ℝ) ^ 2 * (X * (1 + Real.log X)) :=
    mul_le_mul_of_nonneg_left h₃ (by positivity)
  linarith

lemma card_primitiveActivePairs_le_sq (m : ℕ) : #(primitiveActivePairs m) ≤ m ^ 2 := by
  refine (card_le_card ((primitiveActivePairs_subset m).trans
    ((filter_subset _ _).trans (filter_subset _ _)))).trans ?_
  simp [card_product, sq]

/-- For $X = \lceil m^{1/\ell} \rceil$, $k = 8 \ell$, $\eta = 1 / (4 \ell)$ and
$C < \log m$, the hypothesis $(1 + \eta k) \log m + C < (k / 2) \log X$ of the counting step
holds. -/
lemma log_lt_of_ceil_rpow {ℓ m : ℕ} (hℓ : 0 < ℓ) (hm : 0 < m) {C : ℝ}
    (hC : C < Real.log m) :
    (1 + 1 / (4 * (ℓ : ℝ)) * ((8 * ℓ : ℕ) : ℝ)) * Real.log m + C <
      ((8 * ℓ : ℕ) : ℝ) / 2 * Real.log (⌈(m : ℝ) ^ (1 / (ℓ : ℝ))⌉₊ : ℕ) := by
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / (ℓ : ℝ)) := Real.one_le_rpow hm1 (by positivity)
  have hlogX : 1 / (ℓ : ℝ) * Real.log m ≤ Real.log (⌈(m : ℝ) ^ (1 / (ℓ : ℝ))⌉₊ : ℕ) := by
    rw [← Real.log_rpow (by positivity)]
    exact Real.log_le_log (by positivity) (Nat.le_ceil _)
  have e₁ : 1 / (4 * (ℓ : ℝ)) * ((8 * ℓ : ℕ) : ℝ) = 2 := by
    push_cast
    field_simp
    ring
  have e₂ : ((8 * ℓ : ℕ) : ℝ) / 2 = 4 * ℓ := by
    push_cast
    ring
  rw [e₁, e₂]
  have h₁ := mul_le_mul_of_nonneg_left hlogX (show (0 : ℝ) ≤ 4 * ℓ by positivity)
  have e₃ : 4 * (ℓ : ℝ) * (1 / (ℓ : ℝ) * Real.log m) = 4 * Real.log m := by
    field_simp
  linarith

/-- **The conjecture from the truncated Vojta inequality: primitive pairs.** After
hexagon:2612.01710, proof of Theorem A. Take $k = 8 \ell$ and $\eta = 1 / (4 \ell)$ with
$\ell \ge 4 / \varepsilon$. For $\log m > C$ and $X = \lceil m^{1/\ell} \rceil$ the counting
step applies. -/
theorem primitiveBound_of_truncatedVojta (h : TruncatedVojta) : PrimitiveBound := by
  intro ε hε
  obtain ⟨ℓ, hℓ⟩ := exists_nat_ge (4 / ε)
  have hℓ0 : (0 : ℝ) < ℓ := lt_of_lt_of_le (by positivity) hℓ
  have hℓpos : 0 < ℓ := by exact_mod_cast hℓ0
  obtain ⟨C, P, hP, hV⟩ := h (8 * ℓ) (1 / (4 * ℓ)) (by positivity)
  obtain ⟨C₁, hC₁⟩ := card_divisors_le_rpow (show 0 < ε / 4 by positivity)
  refine ⟨P.totalDegree + 4 * C₁ ^ 2 + Real.exp (2 * C), fun m => ?_⟩
  have hK : (0 : ℝ) ≤ P.totalDegree + 4 * C₁ ^ 2 + Real.exp (2 * C) := by positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : primitiveActivePairs 0 = ∅ := by
      simp [primitiveActivePairs, activePairs, cubePairs]
    simp [h0, Real.zero_rpow hε.ne']
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmε : (1 : ℝ) ≤ (m : ℝ) ^ ε := Real.one_le_rpow hm1 hε.le
  by_cases hmC : Real.log m ≤ C
  · have h₁ : (m : ℝ) ≤ Real.exp C := (Real.log_le_iff_le_exp (by positivity)).1 hmC
    have h₂ : (#(primitiveActivePairs m) : ℝ) ≤ (m : ℝ) ^ 2 := by
      exact_mod_cast card_primitiveActivePairs_le_sq m
    have h₃ : (m : ℝ) ^ 2 ≤ Real.exp (2 * C) := by
      rw [show 2 * C = C + C by ring, Real.exp_add, sq]
      exact mul_le_mul h₁ h₁ (by positivity) (by positivity)
    have h₄ : Real.exp (2 * C) ≤ (P.totalDegree + 4 * C₁ ^ 2 + Real.exp (2 * C)) * 1 := by
      have : (0 : ℝ) ≤ P.totalDegree + 4 * C₁ ^ 2 := by positivity
      linarith
    exact h₂.trans (h₃.trans (h₄.trans (mul_le_mul_of_nonneg_left hmε hK)))
  rw [not_le] at hmC
  set X : ℕ := ⌈(m : ℝ) ^ (1 / (ℓ : ℝ))⌉₊ with hXdef
  have hr1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / (ℓ : ℝ)) := Real.one_le_rpow hm1 (by positivity)
  have hX : 0 < X := Nat.ceil_pos.2 (by linarith)
  have hXle : (X : ℝ) ≤ 2 * (m : ℝ) ^ (1 / (ℓ : ℝ)) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (m : ℝ) ^ (1 / (ℓ : ℝ)) by positivity)
    linarith
  have hmain := card_primitiveActivePairs_le_of_vojta (by positivity) hP hV
    (fun j => MvPolynomial.degreeOf_le_totalDegree P j) hX (log_lt_of_ceil_rpow hℓpos hm hmC)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have h₁ : (X : ℝ) * (1 + Real.log X) ≤ 4 * (m : ℝ) ^ (ε / 2) := by
    have hl : Real.log X ≤ X - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hsq : ((m : ℝ) ^ (1 / (ℓ : ℝ))) ^ 2 ≤ (m : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
      have : 4 / ε ≤ (ℓ : ℝ) := hℓ
      rw [div_le_iff₀ hε] at this
      push_cast
      rw [one_div_mul_eq_div, div_le_iff₀ hℓ0]
      linarith
    calc (X : ℝ) * (1 + Real.log X) ≤ X * X := by gcongr; linarith
      _ ≤ (2 * (m : ℝ) ^ (1 / (ℓ : ℝ))) * (2 * (m : ℝ) ^ (1 / (ℓ : ℝ))) := by gcongr
      _ = 4 * ((m : ℝ) ^ (1 / (ℓ : ℝ))) ^ 2 := by ring
      _ ≤ 4 * (m : ℝ) ^ (ε / 2) := by gcongr
  have h₂ : (#m.divisors : ℝ) ^ 2 ≤ C₁ ^ 2 * (m : ℝ) ^ (ε / 2) := by
    calc (#m.divisors : ℝ) ^ 2 ≤ (C₁ * (m : ℝ) ^ (ε / 4)) ^ 2 := by
          gcongr
          exact hC₁ m
      _ = C₁ ^ 2 * (m : ℝ) ^ (ε / 2) := by
          have e : ε / 4 * ((2 : ℕ) : ℝ) = ε / 2 := by
            push_cast
            ring
          rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (ε / 4)) 2,
            ← Real.rpow_mul (by positivity), e]
  have h₃ : (m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (ε / 2) = (m : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (#(primitiveActivePairs m) : ℝ)
      ≤ P.totalDegree + (#m.divisors : ℝ) ^ 2 * (X * (1 + Real.log X)) := hmain
    _ ≤ P.totalDegree * (m : ℝ) ^ ε +
        C₁ ^ 2 * (m : ℝ) ^ (ε / 2) * (4 * (m : ℝ) ^ (ε / 2)) := by
        refine add_le_add ?_ (mul_le_mul h₂ h₁ (by positivity) (by positivity))
        exact le_mul_of_one_le_right (by positivity) hmε
    _ = (P.totalDegree + 4 * C₁ ^ 2) * (m : ℝ) ^ ε := by
        rw [← h₃]
        ring
    _ ≤ (P.totalDegree + 4 * C₁ ^ 2 + Real.exp (2 * C)) * (m : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (2 * C)]) (by positivity)

/-- The truncated Vojta inequality gives $r(n) \ll_\varepsilon n^{\varepsilon}$. -/
theorem sumRep_le_rpow_of_truncatedVojta (h : TruncatedVojta) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, (sumRep {n | Powerful n} n : ℝ) ≤ C * (n : ℝ) ^ ε + 2 :=
  sumRep_le_rpow_of_primitiveBound (primitiveBound_of_truncatedVojta h) hε

/-- **The conjecture from the truncated Vojta inequality.** The statement of `erdos_943`
follows from `TruncatedVojta`. -/
theorem erdos_943_of_truncatedVojta (h : TruncatedVojta) :
    ∃ (o : ℕ → ℝ), o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop, (sumRep {n | Powerful n} n) ≤ (n : ℝ)^(o n) :=
  erdos_943_of_primitiveBound (primitiveBound_of_truncatedVojta h)

/-- The map $(x_1, x_2) \mapsto y_1^2 x_1 + y_2 x_2 \sqrt{-y_1 y_2}$ sends solutions of
$y_1^3 x_1^2 + y_2^3 x_2^2 = n$ injectively to elements of norm $y_1 n$ in
$\mathbb{Z}[\sqrt{-y_1 y_2}]$. So there are at most $6 d(y_1 n)$ solutions. -/
lemma card_quadReps_cube_le (y₁ y₂ n : ℕ) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hn : 0 < n) :
    #(quadReps (y₁ ^ 3) (y₂ ^ 3) n) ≤ 6 * #(y₁ * n).divisors := by
  refine le_trans ?_ (ncard_norm_eq_le (y₁ * y₂) (y₁ * n) (Nat.mul_pos hy₁ hy₂)
    (Nat.mul_pos hy₁ hn))
  rw [← Set.ncard_coe_finset (quadReps (y₁ ^ 3) (y₂ ^ 3) n)]
  refine Set.ncard_le_ncard_of_injOn
    (fun x : ℕ × ℕ =>
      (⟨((y₁ ^ 2 * x.1 : ℕ) : ℤ), ((y₂ * x.2 : ℕ) : ℤ)⟩ : ℤ√(-((y₁ * y₂ : ℕ) : ℤ)))) ?_ ?_
    (finite_setOf_norm_eq (y₁ * y₂) (Nat.mul_pos hy₁ hy₂) _)
  · rintro ⟨x₁, x₂⟩ hx
    simp only [quadReps, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hx
    simp only [Set.mem_ofPred_eq, Zsqrtd.norm_def, ← hx.2]
    push_cast
    ring
  · rintro ⟨x₁, x₂⟩ - ⟨x₁', x₂'⟩ - h
    simp only [Zsqrtd.ext_iff] at h
    have h₁ : y₁ ^ 2 * x₁ = y₁ ^ 2 * x₁' := by exact_mod_cast h.1
    have h₂ : y₂ * x₂ = y₂ * x₂' := by exact_mod_cast h.2
    rw [Nat.eq_of_mul_eq_mul_left (by positivity) h₁, Nat.eq_of_mul_eq_mul_left hy₂ h₂]

/-- For a pair with $W \le X$, the number of solutions $(x_1, x_2)$ is at most
$6 D d(n)^2$, where $D$ bounds $d(u)$ for $u \le X$. Here $y_1 = \gcd(y_1, n) u$ with
$u \le W$, and $d(y_1 n) \le d(u) d(\gcd(y_1, n)) d(n)$. -/
lemma card_quadReps_cube_le_of_coprimePart_le {n X : ℕ} (hn : 0 < n) {y : ℕ × ℕ}
    (hy₁ : 0 < y.1) (hy₂ : 0 < y.2) (hW : coprimePart n y ≤ X) {D : ℝ}
    (hD : ∀ u ∈ Icc 1 X, (#u.divisors : ℝ) ≤ D) :
    (#(quadReps (y.1 ^ 3) (y.2 ^ 3) n) : ℝ) ≤ 6 * D * (#n.divisors : ℝ) ^ 2 := by
  classical
  have hu : 0 < y.1 / y.1.gcd n :=
    Nat.div_pos (Nat.gcd_le_left _ hy₁) (Nat.gcd_pos_of_pos_left _ hy₁)
  have hv : 0 < y.2 / y.2.gcd n :=
    Nat.div_pos (Nat.gcd_le_left _ hy₂) (Nat.gcd_pos_of_pos_left _ hy₂)
  have huX : y.1 / y.1.gcd n ∈ Icc 1 X :=
    mem_Icc.2 ⟨hu, (Nat.le_mul_of_pos_right _ hv).trans hW⟩
  have h₁ : #(y.1 * n).divisors ≤
      #(y.1.gcd n).divisors * #(y.1 / y.1.gcd n).divisors * #n.divisors := by
    calc #(y.1 * n).divisors = #(y.1.gcd n * (y.1 / y.1.gcd n) * n).divisors := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left y.1 n)]
      _ ≤ #(y.1.gcd n * (y.1 / y.1.gcd n)).divisors * #n.divisors := by
          rw [Nat.divisors_mul]
          exact card_mul_le
      _ ≤ #(y.1.gcd n).divisors * #(y.1 / y.1.gcd n).divisors * #n.divisors := by
          refine Nat.mul_le_mul_right _ ?_
          rw [Nat.divisors_mul]
          exact card_mul_le
  have h₂ : #(y.1.gcd n).divisors ≤ #n.divisors :=
    card_le_card (Nat.divisors_subset_of_dvd hn.ne' (Nat.gcd_dvd_right _ _))
  have h₃ : (#(quadReps (y.1 ^ 3) (y.2 ^ 3) n) : ℝ) ≤ 6 * (#(y.1 * n).divisors : ℝ) := by
    exact_mod_cast card_quadReps_cube_le y.1 y.2 n hy₁ hy₂ hn
  have h₄ : (#(y.1 * n).divisors : ℝ) ≤
      (#n.divisors : ℝ) * D * (#n.divisors : ℝ) := by
    calc (#(y.1 * n).divisors : ℝ)
        ≤ (#(y.1.gcd n).divisors : ℝ) * #(y.1 / y.1.gcd n).divisors * #n.divisors := by
          exact_mod_cast h₁
      _ ≤ (#n.divisors : ℝ) * D * (#n.divisors : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (by exact_mod_cast h₂) (hD _ huX) (by positivity) (by positivity)
  calc (#(quadReps (y.1 ^ 3) (y.2 ^ 3) n) : ℝ) ≤ 6 * (#(y.1 * n).divisors : ℝ) := h₃
    _ ≤ 6 * ((#n.divisors : ℝ) * D * (#n.divisors : ℝ)) :=
        mul_le_mul_of_nonneg_left h₄ (by norm_num)
    _ = 6 * D * (#n.divisors : ℝ) ^ 2 := by ring

/-- Under the hypotheses of the counting step,
$\# \{(x_1, y_1, x_2, y_2)\} \le b + 6 D d(n)^4 X (1 + \log X)$, where $D$ bounds $d(u)$ for
$u \le X$. -/
theorem card_paramReps_le_of_vojta {k : ℕ} {η C : ℝ} (hη : 0 ≤ η)
    {P : MvPolynomial (Fin k) ℚ} (hP : P ≠ 0)
    (hV : ∀ t : Fin k → ℚ, (∀ j, 0 < t j ∧ t j < 1) → MvPolynomial.eval t P ≠ 0 →
      (1 - η) * ∑ j, Real.log (t j).den ≤ Real.log (contactRad t) + C)
    {b : ℕ} (hb : ∀ j, P.degreeOf j ≤ b) {n X : ℕ} (hX : 0 < X)
    (hlog : (1 + η * k) * Real.log n + C < k / 2 * Real.log X) {D : ℝ}
    (hD : ∀ u ∈ Icc 1 X, (#u.divisors : ℝ) ≤ D) :
    (#(paramReps n) : ℝ) ≤
      b + 6 * D * (#n.divisors : ℝ) ^ 4 * (X * (1 + Real.log X)) := by
  classical
  have hD0 : 0 ≤ D := le_trans (by positivity) (hD 1 (mem_Icc.2 ⟨le_rfl, hX⟩))
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : paramReps 0 = ∅ := by simp [paramReps]
    rw [h0, card_empty, Nat.cast_zero]
    positivity
  set S := {p ∈ paramReps n | coprimePart n (p.1.2, p.2.2) ≤ X} with hS
  have h₁ : (#{p ∈ paramReps n | X < coprimePart n (p.1.2, p.2.2)} : ℝ) ≤ b := by
    exact_mod_cast card_paramReps_filter_lt_coprimePart_le hη hP hV hb hX hlog
  have hsplit : (#(paramReps n) : ℝ) =
      #S + #{p ∈ paramReps n | X < coprimePart n (p.1.2, p.2.2)} := by
    rw [← card_filter_add_card_filter_not (s := paramReps n)
      (p := fun p => coprimePart n (p.1.2, p.2.2) ≤ X)]
    simp only [not_le]
    push_cast
    rfl
  have hfib : ∀ y ∈ S.image (fun p : (ℕ × ℕ) × ℕ × ℕ => (p.1.2, p.2.2)),
      (#{p ∈ S | (p.1.2, p.2.2) = y} : ℝ) ≤ 6 * D * (#n.divisors : ℝ) ^ 2 := by
    intro y hy
    obtain ⟨p₀, hp₀, rfl⟩ := mem_image.1 hy
    obtain ⟨hp₀', hW⟩ := mem_filter.1 hp₀
    obtain ⟨-, -, hs₁, hs₂, -⟩ := mem_paramReps.1 hp₀'
    have hy₁ : 0 < p₀.1.2 := Nat.pos_of_ne_zero hs₁.ne_zero
    have hy₂ : 0 < p₀.2.2 := Nat.pos_of_ne_zero hs₂.ne_zero
    refine le_trans ?_ (card_quadReps_cube_le_of_coprimePart_le hn
      (y := (p₀.1.2, p₀.2.2)) hy₁ hy₂ hW hD)
    have hle : #{p ∈ S | (p.1.2, p.2.2) = (p₀.1.2, p₀.2.2)} ≤
        #(quadReps (p₀.1.2 ^ 3) (p₀.2.2 ^ 3) n) := by
      refine card_le_card_of_injOn (fun p : (ℕ × ℕ) × ℕ × ℕ => (p.1.1, p.2.1)) ?_ ?_
      · intro p hp
        obtain ⟨hpS, hpy⟩ := mem_filter.1 (mem_coe.1 hp)
        obtain ⟨hx₁, hx₂, -, -, h⟩ := mem_paramReps.1 (mem_filter.1 hpS).1
        simp only [Prod.mk.injEq] at hpy
        rw [hpy.1, hpy.2] at h
        exact mem_coe.2 (mem_quadReps_of_eq hx₁ hx₂ hy₁ hy₂ h)
      · intro p hp q hq hpq
        have hpy := (mem_filter.1 (mem_coe.1 hp)).2
        have hqy := (mem_filter.1 (mem_coe.1 hq)).2
        simp only [Prod.mk.injEq] at hpy hqy hpq
        exact Prod.ext (Prod.ext hpq.1 (hpy.1.trans hqy.1.symm))
          (Prod.ext hpq.2 (hpy.2.trans hqy.2.symm))
    exact_mod_cast hle
  have himg : (#(S.image fun p : (ℕ × ℕ) × ℕ × ℕ => (p.1.2, p.2.2)) : ℝ) ≤
      (#n.divisors : ℝ) ^ 2 * (X * (1 + Real.log X)) := by
    have h := card_le_card_divisors_sq_mul_of_coprimePart_le (m := n) (X := X) hn.ne'
      (T := S.image fun p : (ℕ × ℕ) × ℕ × ℕ => (p.1.2, p.2.2)) (fun y hy => by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
        obtain ⟨hp', hW⟩ := mem_filter.1 hp
        obtain ⟨-, -, hs₁, hs₂, -⟩ := mem_paramReps.1 hp'
        exact ⟨Nat.pos_of_ne_zero hs₁.ne_zero, Nat.pos_of_ne_zero hs₂.ne_zero, hW⟩)
    calc (#(S.image fun p : (ℕ × ℕ) × ℕ × ℕ => (p.1.2, p.2.2)) : ℝ)
        ≤ (#n.divisors : ℝ) ^ 2 * #{p ∈ Icc 1 X ×ˢ Icc 1 X | p.1 * p.2 ≤ X} := by
          exact_mod_cast h
      _ ≤ (#n.divisors : ℝ) ^ 2 * (X * (1 + Real.log X)) :=
          mul_le_mul_of_nonneg_left (card_filter_mul_le X) (by positivity)
  have hS' : (#S : ℝ) ≤ 6 * D * (#n.divisors : ℝ) ^ 4 * (X * (1 + Real.log X)) := by
    calc (#S : ℝ) = ∑ y ∈ S.image (fun p : (ℕ × ℕ) × ℕ × ℕ => (p.1.2, p.2.2)),
          (#{p ∈ S | (p.1.2, p.2.2) = y} : ℝ) := by
          rw [card_eq_sum_card_image (fun p : (ℕ × ℕ) × ℕ × ℕ => (p.1.2, p.2.2)) S]
          push_cast
          rfl
      _ ≤ ∑ _y ∈ S.image (fun p : (ℕ × ℕ) × ℕ × ℕ => (p.1.2, p.2.2)),
          6 * D * (#n.divisors : ℝ) ^ 2 := sum_le_sum hfib
      _ = #(S.image fun p : (ℕ × ℕ) × ℕ × ℕ => (p.1.2, p.2.2)) *
          (6 * D * (#n.divisors : ℝ) ^ 2) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (#n.divisors : ℝ) ^ 2 * (X * (1 + Real.log X)) *
          (6 * D * (#n.divisors : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right himg (by positivity)
      _ = 6 * D * (#n.divisors : ℝ) ^ 4 * (X * (1 + Real.log X)) := by ring
  rw [hsplit]
  linarith

/-- The explicit bound for $r(n)$ from the truncated inequality with $k = 8 \ell$ and
$\eta = 1 / (4 \ell)$: if $C(\ell) < \log n$ and $X = \lceil n^{1/\ell} \rceil$, then
$r(n) \le 2 + b(\ell) + 6 D d(n)^4 X (1 + \log X)$. -/
theorem sumRep_le_of_truncatedVojtaWith {C : ℕ → ℝ} {b : ℕ → ℕ} (h : TruncatedVojtaWith C b)
    {ℓ n : ℕ} (hℓ : 0 < ℓ) (hn : 0 < n) (hC : C ℓ < Real.log n) {D : ℝ}
    (hD : ∀ u ∈ Icc 1 ⌈(n : ℝ) ^ (1 / (ℓ : ℝ))⌉₊, (#u.divisors : ℝ) ≤ D) :
    (sumRep {n | Powerful n} n : ℝ) ≤ 2 + b ℓ + 6 * D * (#n.divisors : ℝ) ^ 4 *
      ((⌈(n : ℝ) ^ (1 / (ℓ : ℝ))⌉₊ : ℕ) *
        (1 + Real.log (⌈(n : ℝ) ^ (1 / (ℓ : ℝ))⌉₊ : ℕ))) := by
  obtain ⟨P, hP, hb, hV⟩ := h ℓ hℓ
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (ℓ : ℝ)) := Real.one_le_rpow hn1 (by positivity)
  have hX : 0 < ⌈(n : ℝ) ^ (1 / (ℓ : ℝ))⌉₊ := Nat.ceil_pos.2 (by linarith)
  have hmain := card_paramReps_le_of_vojta (η := 1 / (4 * (ℓ : ℝ))) (by positivity) hP hV hb hX
    (log_lt_of_ceil_rpow hℓ hn hC) hD
  have h₁ : (sumRep {n | Powerful n} n : ℝ) ≤ #(paramReps n) + 2 := by
    exact_mod_cast sumRep_le_card_paramReps_add_two n
  linarith

/-! ### The rate -/

/-- **The maximal order from the truncated Vojta inequality with a rate.** Assume the
truncated inequality for $k = 8 \ell$ and $\eta = 1 / (4 \ell)$ with constant $C(\ell)$ and
exceptional degree $b(\ell)$, where $C(\ell) \le e^{A \ell}$ and
$\log b(\ell) \le e^{A \ell}$ for all large $\ell$. Then for every $\delta > 0$ and all
large $n$,
$$r(n) \le n^{(A + 4 \log 2 + \delta) / \log \log n}.$$
The proof takes $\ell = \lceil \log \log n / (A + \delta / 5) \rceil$ and uses Wigert's
bound for $d(n)^4$. -/
theorem sumRep_le_rpow_div_log_log_of_truncatedVojtaWith {C : ℕ → ℝ} {b : ℕ → ℕ} {A : ℝ}
    (hA : 0 < A) (h : TruncatedVojtaWith C b)
    (hC : ∀ᶠ ℓ : ℕ in atTop, C ℓ ≤ Real.exp (A * ℓ))
    (hb : ∀ᶠ ℓ : ℕ in atTop, Real.log (b ℓ) ≤ Real.exp (A * ℓ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (sumRep {n | Powerful n} n : ℝ) ≤
      (n : ℝ) ^ ((A + 4 * Real.log 2 + δ) / Real.log (Real.log n)) := by
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 (hC.and hb)
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℝ, δ₁ = δ / 5 := ⟨_, rfl⟩
  have hδ₁0 : 0 < δ₁ := by rw [hδ₁]; positivity
  have hAδ : 0 < A + δ₁ := by positivity
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = δ₁ / (A + δ₁) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  obtain ⟨δ₃, hδ₃⟩ : ∃ δ₃ : ℝ, δ₃ = δ / (5 * (A + δ₁)) := ⟨_, rfl⟩
  have hδ₃0 : 0 < δ₃ := by rw [hδ₃]; positivity
  obtain ⟨C₁, hC₁⟩ := card_divisors_le_rpow hδ₃0
  have hC₁1 : 1 ≤ C₁ := by simpa using hC₁ 1
  have hC₁0 : 0 < C₁ := by linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 3 + 12 * C₁ * (2 : ℝ) ^ δ₃ := ⟨_, rfl⟩
  have hM3 : 3 ≤ M := by
    have : (0 : ℝ) ≤ 12 * C₁ * (2 : ℝ) ^ δ₃ := by positivity
    linarith
  filter_upwards [tendsto_log_log_natCast_atTop.eventually_ge_atTop 1,
    tendsto_log_log_natCast_atTop.eventually_ge_atTop ((A + δ₁) * ℓ₀),
    card_divisors_le_rpow_div_log_log (show 0 < δ / 20 by positivity),
    tendsto_log_log_natCast_atTop.eventually (eventually_mul_sq_le_exp (2 * Real.exp A) hθ0),
    tendsto_log_log_natCast_atTop.eventually (eventually_mul_sq_le_exp (15 / δ) one_pos),
    tendsto_log_log_natCast_atTop.eventually
      (eventually_mul_sq_le_exp (5 * Real.log M / δ) one_pos)]
    with n hz1 hzℓ hW h3 h4 h5
  obtain ⟨hL, hLz, hn0⟩ := exp_log_log_eq hz1
  have hnpos : 0 < n := by exact_mod_cast hn0
  have hpow : ∀ c : ℝ, (n : ℝ) ^ c = Real.exp (c * Real.log n) := fun c => by
    rw [Real.rpow_def_of_pos hn0, mul_comm]
  have hexp : ∀ {ℓ : ℕ}, 0 < ℓ → C ℓ < Real.log n → ∀ D : ℝ,
      (∀ u ∈ Icc 1 ⌈(n : ℝ) ^ (1 / (ℓ : ℝ))⌉₊, (#u.divisors : ℝ) ≤ D) →
      (sumRep {n | Powerful n} n : ℝ) ≤ 2 + b ℓ + 6 * D * (#n.divisors : ℝ) ^ 4 *
        ((⌈(n : ℝ) ^ (1 / (ℓ : ℝ))⌉₊ : ℕ) *
          (1 + Real.log (⌈(n : ℝ) ^ (1 / (ℓ : ℝ))⌉₊ : ℕ))) :=
    fun hℓ hCℓ _ hD => sumRep_le_of_truncatedVojtaWith h hℓ hnpos hCℓ hD
  generalize Real.log (n : ℝ) = L at *
  generalize Real.log L = z at *
  rw [one_mul, hLz] at h4 h5
  have hz0 : 0 < z := by linarith
  have hzz : z ≤ z ^ 2 := by
    calc z = z * 1 := (mul_one z).symm
      _ ≤ z * z := mul_le_mul_of_nonneg_left hz1 hz0.le
      _ = z ^ 2 := (sq z).symm
  have hy0 : 0 < L / z := by positivity
  -- the choice of `ℓ`
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℕ, ℓ = ⌈z / (A + δ₁)⌉₊ := ⟨_, rfl⟩
  have hℓpos : 0 < ℓ := by
    rw [hℓdef]
    exact Nat.ceil_pos.2 (by positivity)
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓpos
  have hℓge : z / (A + δ₁) ≤ ℓ := by
    rw [hℓdef]
    exact Nat.le_ceil _
  have hℓlt : (ℓ : ℝ) < z / (A + δ₁) + 1 := by
    rw [hℓdef]
    exact Nat.ceil_lt_add_one (by positivity)
  have hℓ₀ℓ : ℓ₀ ≤ ℓ := by
    have h₁ : (ℓ₀ : ℝ) ≤ z / (A + δ₁) := by
      rw [le_div_iff₀ hAδ]
      linarith
    exact_mod_cast h₁.trans hℓge
  obtain ⟨hCℓ, hbℓ⟩ := hℓ₀ ℓ hℓ₀ℓ
  -- `exp (A * ℓ) ≤ (L / z) / 2`
  have hθ1 : A / (A + δ₁) = 1 - θ := by
    rw [hθ]
    field_simp
    ring
  have hAℓ : A * (ℓ : ℝ) ≤ A + (1 - θ) * z := by
    have h₁ : A * (ℓ : ℝ) ≤ A * (z / (A + δ₁) + 1) :=
      mul_le_mul_of_nonneg_left hℓlt.le hA.le
    have h₂ : A * (z / (A + δ₁) + 1) = A + A / (A + δ₁) * z := by ring
    rw [h₂, hθ1] at h₁
    exact h₁
  have hF1 : Real.exp (A * ℓ) ≤ L / z / 2 := by
    have he : Real.exp ((1 - θ) * z) * Real.exp (θ * z) = L := by
      rw [← Real.exp_add, ← hLz]
      congr 1
      ring
    have h₁ : Real.exp (A * ℓ) ≤ Real.exp A * Real.exp ((1 - θ) * z) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 hAℓ
    have h₂ : Real.exp A * Real.exp ((1 - θ) * z) * (z * 2) ≤ L := by
      calc Real.exp A * Real.exp ((1 - θ) * z) * (z * 2)
          ≤ Real.exp A * Real.exp ((1 - θ) * z) * (z ^ 2 * 2) := by
            gcongr
        _ = Real.exp ((1 - θ) * z) * (2 * Real.exp A * z ^ 2) := by ring
        _ ≤ Real.exp ((1 - θ) * z) * Real.exp (θ * z) := by gcongr
        _ = L := he
    rw [div_div, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans h₂
  have hyL : L / z ≤ L := div_le_self hL.le hz1
  have hCL : C ℓ < L := by linarith
  have hbexp : (b ℓ : ℝ) ≤ Real.exp (L / z / 2) := by
    rcases Nat.eq_zero_or_pos (b ℓ) with h0 | hpos
    · rw [h0, Nat.cast_zero]
      positivity
    · have hpos' : (0 : ℝ) < b ℓ := by exact_mod_cast hpos
      calc (b ℓ : ℝ) = Real.exp (Real.log (b ℓ)) := (Real.exp_log hpos').symm
        _ ≤ Real.exp (L / z / 2) := Real.exp_le_exp.2 (hbℓ.trans hF1)
  -- the threshold `X`
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (ℓ : ℝ)) := Real.one_le_rpow hn1 (by positivity)
  have hr : (n : ℝ) ^ (1 / (ℓ : ℝ)) ≤ Real.exp ((A + δ₁) * (L / z)) := by
    rw [hpow]
    refine Real.exp_le_exp.2 ?_
    have h₁ : 1 / (ℓ : ℝ) ≤ (A + δ₁) / z := by
      rw [div_le_div_iff₀ hℓ0 hz0, one_mul]
      have := (div_le_iff₀ hAδ).1 hℓge
      linarith
    calc 1 / (ℓ : ℝ) * L ≤ (A + δ₁) / z * L := mul_le_mul_of_nonneg_right h₁ hL.le
      _ = (A + δ₁) * (L / z) := by ring
  have hrn : (n : ℝ) ^ (1 / (ℓ : ℝ)) ≤ n := by
    have h₁ : 1 / (ℓ : ℝ) ≤ 1 := by
      rw [div_le_one hℓ0]
      exact_mod_cast hℓpos
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 h₁
  have hmain := hexp hℓpos hCL
  obtain ⟨X, hXdef⟩ : ∃ X : ℕ, X = ⌈(n : ℝ) ^ (1 / (ℓ : ℝ))⌉₊ := ⟨_, rfl⟩
  rw [← hXdef] at hmain
  have hX1 : (1 : ℝ) ≤ X := by
    rw [hXdef]
    exact hr1.trans (Nat.le_ceil _)
  have hXlt : (X : ℝ) < (n : ℝ) ^ (1 / (ℓ : ℝ)) + 1 := by
    rw [hXdef]
    exact Nat.ceil_lt_add_one (by positivity)
  have hXle : (X : ℝ) ≤ 2 * Real.exp ((A + δ₁) * (L / z)) := by linarith
  have hL2 : 2 ≤ L := by
    rw [← hLz]
    linarith [Real.add_one_le_exp z]
  have hlogX : 1 + Real.log X ≤ Real.exp (δ / 5 * (L / z)) := by
    have h₁ : Real.log X ≤ Real.log 2 + L := by
      have h₂ : (X : ℝ) ≤ 2 * Real.exp L := by
        have : (n : ℝ) = Real.exp L := by
          have := hpow 1
          rwa [Real.rpow_one, one_mul] at this
        rw [← this]
        linarith
      have h₃ := Real.log_le_log (by linarith) h₂
      rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h₃
    have h₂ : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have h₃ : 2 + L ≤ Real.exp (3 * z) := by
      have e : Real.exp (3 * z) = L * Real.exp (2 * z) := by
        rw [← hLz, ← Real.exp_add]
        congr 1
        ring
      have h₄ : 3 ≤ Real.exp (2 * z) := by linarith [Real.add_one_le_exp (2 * z)]
      rw [e]
      calc 2 + L ≤ L * 3 := by linarith
        _ ≤ L * Real.exp (2 * z) := mul_le_mul_of_nonneg_left h₄ hL.le
    have h₄ : 3 * z ≤ δ / 5 * (L / z) := by
      rw [← mul_div_assoc, le_div_iff₀ hz0]
      have h₅ := mul_le_mul_of_nonneg_left h4 hδ.le
      have e : δ * (15 / δ * z ^ 2) = 15 * z ^ 2 := by
        field_simp
      rw [e] at h₅
      calc 3 * z * z = 15 * z ^ 2 / 5 := by ring
        _ ≤ δ * L / 5 := div_le_div_of_nonneg_right h₅ (by norm_num)
        _ = δ / 5 * L := by ring
    calc 1 + Real.log X ≤ 2 + L := by linarith
      _ ≤ Real.exp (3 * z) := h₃
      _ ≤ Real.exp (δ / 5 * (L / z)) := Real.exp_le_exp.2 h₄
  -- the bound `D` for the divisor function up to `X`
  have hD : ∀ u ∈ Icc 1 X, (#u.divisors : ℝ) ≤ C₁ * (X : ℝ) ^ δ₃ := by
    intro u hu
    refine (hC₁ u).trans (mul_le_mul_of_nonneg_left ?_ hC₁0.le)
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (mem_Icc.1 hu).2) hδ₃0.le
  have hDle : C₁ * (X : ℝ) ^ δ₃ ≤ C₁ * (2 : ℝ) ^ δ₃ * Real.exp (δ / 5 * (L / z)) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁0.le
    calc (X : ℝ) ^ δ₃ ≤ (2 * Real.exp ((A + δ₁) * (L / z))) ^ δ₃ :=
          Real.rpow_le_rpow (by positivity) hXle hδ₃0.le
      _ = (2 : ℝ) ^ δ₃ * Real.exp (δ / 5 * (L / z)) := by
          rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2
          rw [hδ₃]
          field_simp
  -- Wigert's bound for `d(n) ^ 4`
  have hτ : (#n.divisors : ℝ) ^ 4 ≤ Real.exp ((4 * Real.log 2 + δ / 5) * (L / z)) := by
    rw [hpow] at hW
    calc (#n.divisors : ℝ) ^ 4 ≤ Real.exp ((Real.log 2 + δ / 20) / z * L) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hW 4
      _ = Real.exp ((4 * Real.log 2 + δ / 5) * (L / z)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
  have hmain' := hmain (C₁ * (X : ℝ) ^ δ₃) hD
  -- the main term
  have hlogX0 : 0 ≤ 1 + Real.log X := by
    have := Real.log_nonneg hX1
    linarith
  have hterm : 6 * (C₁ * (X : ℝ) ^ δ₃) * (#n.divisors : ℝ) ^ 4 * (X * (1 + Real.log X)) ≤
      12 * C₁ * (2 : ℝ) ^ δ₃ * Real.exp ((A + 4 * Real.log 2 + 4 * δ / 5) * (L / z)) := by
    have e : (A + 4 * Real.log 2 + 4 * δ / 5) * (L / z) =
        δ / 5 * (L / z) + (4 * Real.log 2 + δ / 5) * (L / z) +
          ((A + δ₁) * (L / z) + δ / 5 * (L / z)) := by
      rw [hδ₁]
      ring
    calc 6 * (C₁ * (X : ℝ) ^ δ₃) * (#n.divisors : ℝ) ^ 4 * (X * (1 + Real.log X))
        ≤ 6 * (C₁ * (2 : ℝ) ^ δ₃ * Real.exp (δ / 5 * (L / z))) *
            Real.exp ((4 * Real.log 2 + δ / 5) * (L / z)) *
            (2 * Real.exp ((A + δ₁) * (L / z)) * Real.exp (δ / 5 * (L / z))) := by
          gcongr
      _ = 12 * C₁ * (2 : ℝ) ^ δ₃ *
            Real.exp ((A + 4 * Real.log 2 + 4 * δ / 5) * (L / z)) := by
          rw [e, Real.exp_add, Real.exp_add, Real.exp_add]
          ring
  -- absorb the constants
  have hE1 : (1 : ℝ) ≤ Real.exp ((A + 4 * Real.log 2 + 4 * δ / 5) * (L / z)) :=
    Real.one_le_exp (by positivity)
  have hE2 : Real.exp (L / z / 2) ≤
      Real.exp ((A + 4 * Real.log 2 + 4 * δ / 5) * (L / z)) := by
    refine Real.exp_le_exp.2 ?_
    have : (1 : ℝ) / 2 * (L / z) ≤ (A + 4 * Real.log 2 + 4 * δ / 5) * (L / z) :=
      mul_le_mul_of_nonneg_right (by linarith) hy0.le
    linarith
  have hMexp : M ≤ Real.exp (δ / 5 * (L / z)) := by
    have hM0 : 0 < M := by linarith
    have hlM : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
    have h₁ : Real.log M ≤ δ / 5 * (L / z) := by
      rw [← mul_div_assoc, le_div_iff₀ hz0]
      have h₂ := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ δ / 5 by positivity)
      have e : δ / 5 * (5 * Real.log M / δ * z ^ 2) = Real.log M * z ^ 2 := by
        field_simp
      have h₃ : Real.log M * z ≤ Real.log M * z ^ 2 :=
        mul_le_mul_of_nonneg_left hzz hlM
      rw [e] at h₂
      linarith
    calc M = Real.exp (Real.log M) := (Real.exp_log hM0).symm
      _ ≤ Real.exp (δ / 5 * (L / z)) := Real.exp_le_exp.2 h₁
  calc (sumRep {n | Powerful n} n : ℝ)
      ≤ 2 + b ℓ + 6 * (C₁ * (X : ℝ) ^ δ₃) * (#n.divisors : ℝ) ^ 4 *
          (X * (1 + Real.log X)) := hmain'
    _ ≤ M * Real.exp ((A + 4 * Real.log 2 + 4 * δ / 5) * (L / z)) := by
        have e : M * Real.exp ((A + 4 * Real.log 2 + 4 * δ / 5) * (L / z)) =
            3 * Real.exp ((A + 4 * Real.log 2 + 4 * δ / 5) * (L / z)) +
              12 * C₁ * (2 : ℝ) ^ δ₃ *
                Real.exp ((A + 4 * Real.log 2 + 4 * δ / 5) * (L / z)) := by
          rw [hM]
          ring
        rw [e]
        linarith
    _ ≤ Real.exp (δ / 5 * (L / z)) *
          Real.exp ((A + 4 * Real.log 2 + 4 * δ / 5) * (L / z)) :=
        mul_le_mul_of_nonneg_right hMexp (Real.exp_pos _).le
    _ = (n : ℝ) ^ ((A + 4 * Real.log 2 + δ) / z) := by
        rw [hpow, ← Real.exp_add]
        congr 1
        ring

/-- The same bound with the constant $2 A + 4 \log 2$. -/
theorem sumRep_le_rpow_two_mul_div_log_log_of_truncatedVojtaWith {C : ℕ → ℝ} {b : ℕ → ℕ}
    {A : ℝ} (hA : 0 < A) (h : TruncatedVojtaWith C b)
    (hC : ∀ᶠ ℓ : ℕ in atTop, C ℓ ≤ Real.exp (A * ℓ))
    (hb : ∀ᶠ ℓ : ℕ in atTop, Real.log (b ℓ) ≤ Real.exp (A * ℓ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (sumRep {n | Powerful n} n : ℝ) ≤
      (n : ℝ) ^ ((2 * A + 4 * Real.log 2 + δ) / Real.log (Real.log n)) := by
  filter_upwards [sumRep_le_rpow_div_log_log_of_truncatedVojtaWith hA h hC hb hδ,
    tendsto_log_log_natCast_atTop.eventually_ge_atTop 1] with n hn hz1
  obtain ⟨-, -, hn0⟩ := exp_log_log_eq hz1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.cast_pos.1 hn0
  refine hn.trans (Real.rpow_le_rpow_of_exponent_le hn1 ?_)
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- **The maximal order, in the $o(1)$ form.** Under the hypotheses of
`sumRep_le_rpow_div_log_log_of_truncatedVojtaWith`,
$r(n) \le n^{(A + 4 \log 2 + o(1)) / \log \log n}$. -/
theorem exists_isLittleO_sumRep_le_of_truncatedVojtaWith {C : ℕ → ℝ} {b : ℕ → ℕ} {A : ℝ}
    (hA : 0 < A) (h : TruncatedVojtaWith C b)
    (hC : ∀ᶠ ℓ : ℕ in atTop, C ℓ ≤ Real.exp (A * ℓ))
    (hb : ∀ᶠ ℓ : ℕ in atTop, Real.log (b ℓ) ≤ Real.exp (A * ℓ)) :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop,
      (sumRep {n | Powerful n} n : ℝ) ≤
        (n : ℝ) ^ ((A + 4 * Real.log 2 + o n) / Real.log (Real.log n)) :=
  exists_isLittleO_of_eventually_le_rpow_div_log_log (sumRep {n | Powerful n})
    (by have := Real.log_pos one_lt_two; positivity)
    fun _ hδ => sumRep_le_rpow_div_log_log_of_truncatedVojtaWith hA h hC hb hδ

/-- The $o(1)$ form with the constant $2 A + 4 \log 2$:
$r(n) \le n^{(2 A + 4 \log 2 + o(1)) / \log \log n}$. -/
theorem exists_isLittleO_sumRep_le_two_mul_of_truncatedVojtaWith {C : ℕ → ℝ} {b : ℕ → ℕ}
    {A : ℝ} (hA : 0 < A) (h : TruncatedVojtaWith C b)
    (hC : ∀ᶠ ℓ : ℕ in atTop, C ℓ ≤ Real.exp (A * ℓ))
    (hb : ∀ᶠ ℓ : ℕ in atTop, Real.log (b ℓ) ≤ Real.exp (A * ℓ)) :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop,
      (sumRep {n | Powerful n} n : ℝ) ≤
        (n : ℝ) ^ ((2 * A + 4 * Real.log 2 + o n) / Real.log (Real.log n)) :=
  exists_isLittleO_of_eventually_le_rpow_div_log_log (sumRep {n | Powerful n})
    (by have := Real.log_pos one_lt_two; positivity)
    fun _ hδ => sumRep_le_rpow_two_mul_div_log_log_of_truncatedVojtaWith hA h hC hb hδ

end Erdos943
