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
public import Erdos943SevenEighteenths.VojtaDefs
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
inequality for $(\mathbb{P}^1)^k$ marked at $0, 1, \infty$. This is a special case of
Conjecture 2.3 of [Vo98]. It is open. The argument follows the proof of Theorem A of
[hexagon:2612.01710]. This file does not prove Erdős Problem 943.

**The hypotheses.** They are defined in `VojtaDefs.lean`. `TruncatedVojta`: for all $k$ and
$\eta > 0$ there are $C$ and a nonzero polynomial $P$ such that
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

**The rate.** The pairs that can occur are the admissible pairs $(h_1, h_2)$ of
`genusPairs n`: divisors of `powRad 2 n`, the product of the primes $p$ with $p^2 \mid n$,
whose common primes satisfy $p^3 \mid n$. A pair with $W \le X$ has at most $6 D$ times its
weight `genusUnram n h₁ h₂` solutions, where $D$ bounds $d(u)$ for $u \le X$
(`card_quadReps_cube_le_of_coprimePart_le`). So
$$r(n) \le 2 + b(\ell) + 6 D \Big(\sum_{(h_1, h_2)} \texttt{genusUnram}\Big) X (1 + \log X)$$
(`sumRep_le_of_truncatedVojtaWith`). Both the admissibility and the weight are local, so the
sum is a product over the primes of $n$ with local factor `genusLocal`: $L(e) = 2e + 5$ for
$e \ge 3$, $L(2) = 5$, and $L(e) = e + 1$ for $e \le 1$ (`sum_genusPairs_eq_prod`). Its maximal
order is $\tfrac12 \log 5$, attained at $e = 2$, by the machinery of `Wigert.lean`
(`sum_genusPairs_le_rpow_div_log_log`). Hence, if $C(\ell) \le e^{A \ell}$ and
$\log b(\ell) \le e^{A \ell}$ for all large $\ell$, then
$r(n) \le n^{(A + \tfrac12 \log 5 + \delta) / \log \log n}$ for all large $n$
(`sumRep_le_rpow_div_log_log_of_truncatedVojtaWith`), with $o(1)$ form
`exists_isLittleO_sumRep_le_of_truncatedVojtaWith`.

**The constant $A$.** It is not a cost of the method. It is a fixed input to
`sumRep_le_rpow_div_log_log_of_truncatedVojtaWith`, whose proof takes
$\ell = \lceil \log \log n / (A + \delta / 5) \rceil$. For each target $\delta > 0$ the
subexponential form applies that theorem with $A = \delta / 2$ and $\delta / 2$ for the
remaining error, giving the exponent $\tfrac12 \log 5 + \delta$. If $C$ and
$\ell \mapsto \log b(\ell)$ are `IsSubexponential`, which a bound polynomial in $\ell$ gives
(`isSubexponential_of_eventually_le_mul_pow`), then
$r(n) \le n^{(\tfrac12 \log 5 + o(1)) / \log \log n}$
(`exists_isLittleO_sumRep_le_of_isSubexponential`). The growth condition on $C$ and $b$ is our
own. It is not in [Vo98] or in [hexagon:2612.01710].

**The ramified primes.** The weight `genusUnram` drops the primes $p$ that divide $y_1 y_2$
exactly once. At such a $p$ a primitive solution of $x^2 + y_1 y_2 y^2 = m$ has $p \mid x$, so
$v_p(m) \le 1$ and the local count is $1$ rather than $v_p(m) + 1$
(`ncard_norm_eq_le_prod`, `card_le_six_mul_prod`). These four lemmas refine the divisor bound
of `Proof.lean`, which does not change.
-/

@[expose] public section

open AdditiveCombinatorics Nat Filter Finset Asymptotics

namespace Erdos943

/-! ### The divisor bound at the ramified primes -/

/-- A prime dividing both $D$ and $n = x^2 + D y^2$ divides $x$, for $(x, y)$ primitive. -/
lemma dvd_fst_of_prime_dvd {D n : ℕ} {x y : ℤ} (h : x ^ 2 + D * y ^ 2 = n) {p : ℕ}
    (hp : p.Prime) (hpD : p ∣ D) (hpn : (p : ℤ) ∣ (n : ℤ)) : (p : ℤ) ∣ x := by
  have hpZ : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine hpZ.dvd_of_dvd_pow (n := 2) ?_
  have h₁ : (p : ℤ) ∣ (n : ℤ) - D * y ^ 2 :=
    dvd_sub hpn (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 hpD) _)
  rwa [← h, add_sub_cancel_right] at h₁

/-- **Ramified primes carry no exponent.** For squarefree $D$ and $p \mid D$, a primitive
solution of $x^2 + D y^2 = n$ forces $v_p(n) \le 1$: the prime divides $x$, so $p^2$ divides
$x^2$, while $v_p(D y^2) = 1$. -/
lemma factorization_le_one_of_prime_dvd {D n : ℕ} (hD : Squarefree D) (hn : n ≠ 0)
    {x y : ℤ} (hxy : IsCoprime x y) (h : x ^ 2 + D * y ^ 2 = n) {p : ℕ} (hp : p.Prime)
    (hpD : p ∣ D) : n.factorization p ≤ 1 := by
  by_contra hc
  have hpZ : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2 : (p : ℤ) ^ 2 ∣ (n : ℤ) := by
    have h₁ : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn).2 (by omega)
    exact_mod_cast h₁
  have hx : (p : ℤ) ∣ x :=
    dvd_fst_of_prime_dvd h hp hpD ((dvd_pow_self _ two_ne_zero).trans h2)
  have hy : ¬ (p : ℤ) ∣ y := fun hy => hpZ.not_isUnit (hxy.isUnit_of_dvd' hx hy)
  have hDy : (p : ℤ) ^ 2 ∣ (D : ℤ) * y ^ 2 := by
    have h₁ := dvd_sub h2 (pow_dvd_pow_of_dvd hx 2)
    rwa [← h, add_sub_cancel_left] at h₁
  have hD2 : (p : ℤ) ^ 2 ∣ (D : ℤ) :=
    hpZ.pow_dvd_of_dvd_mul_right 2 (fun hc => hy (hpZ.dvd_of_dvd_pow hc)) hDy
  have hpp : p * p ∣ D := by
    rw [← sq]
    exact_mod_cast hD2
  exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hD p hpp))

/-- For squarefree $D$, a finite set of solutions of $x^2 + D y^2 = m$ has at most
$6 \prod_{p \nmid D} (v_p(m) + 1)$ elements. Each solution gets an exponent
$a_p \in \{0, \dots, v_p(m)\}$ for every prime $p \mid m$, and two solutions with the same
exponents satisfy $m \mid 2 (x y' - x' y)$. At a prime $p \mid D$ the exponent is forced to
be $\lfloor v_p(m)/2 \rfloor$, because `factorization_le_one_of_prime_dvd` leaves no room in
the primitive part. -/
lemma card_le_six_mul_prod {D m : ℕ} (hD : Squarefree D) (hm : 0 < m)
    (S : Finset (ℤ × ℤ)) (hS : ∀ z ∈ S, z.1 ^ 2 + D * z.2 ^ 2 = m)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ p ∣ D) :
    #S ≤ 6 * ∏ p ∈ m.primeFactors \ T, (m.factorization p + 1) := by
  classical
  have hD0 : 0 < D := Nat.pos_of_ne_zero hD.ne_zero
  choose! d n x₁ y₁ hd hn hmd hx hy hcop hnorm using
    fun z (hz : z ∈ S) => exists_primitive_of_sq_add_eq hm (hS z hz)
  -- A reference primitive solution for each value of `d`.
  have href : ∀ δ : ℕ, ∃ w : ℤ × ℤ, ∀ z ∈ S, d z = δ →
      IsCoprime w.1 w.2 ∧ w.1 ^ 2 + D * w.2 ^ 2 = n z := by
    intro δ
    by_cases hδ : ∃ z ∈ S, d z = δ
    · obtain ⟨z₀, hz₀, rfl⟩ := hδ
      refine ⟨(x₁ z₀, y₁ z₀), fun z hz hdz => ⟨hcop z₀ hz₀, ?_⟩⟩
      have h₁ := hmd z hz
      rw [hdz, hmd z₀ hz₀] at h₁
      rw [← Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero (hd z₀ hz₀)) 2) h₁]
      exact hnorm z₀ hz₀
    · exact ⟨(0, 0), fun z hz hdz => absurd ⟨z, hz, hdz⟩ hδ⟩
  choose w hw using href
  -- The side of the reference solution on which `z` lies at `p`.
  let σ : ℕ → ℤ × ℤ → Prop := fun p z =>
    (p : ℤ) ^ crossExp p ((n z).factorization p) ∣ x₁ z * (w (d z)).2 - (w (d z)).1 * y₁ z
  let Φ : ℤ × ℤ → (p : ℕ) → p ∈ m.primeFactors → ℕ := fun z p _ =>
    if σ p z then (d z).factorization p else m.factorization p - (d z).factorization p
  have hfac : ∀ z ∈ S, ∀ p,
      m.factorization p = 2 * (d z).factorization p + (n z).factorization p := by
    intro z hz p
    conv_lhs => rw [hmd z hz]
    rw [Nat.factorization_mul (pow_ne_zero 2 (hd z hz)) (hn z hz), Nat.factorization_pow]
    simp
  have hσ : ∀ z p, ¬ σ p z → (n z).factorization p ≠ 0 := by
    intro z p hs h0
    exact hs (by simp [σ, h0, crossExp])
  have hzero : ∀ z ∈ S, ∀ p ∉ m.primeFactors,
      (d z).factorization p = 0 ∧ (n z).factorization p = 0 := by
    intro z hz p hp
    have h0 : m.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    have h₁ := hfac z hz p
    omega
  have hkey : ∀ z ∈ S, ∀ z' ∈ S, Φ z = Φ z' → (m : ℤ) ∣ 2 * (z.1 * z'.2 - z'.1 * z.2) := by
    intro z hz z' hz' hΦ
    have hdec : ∀ p ∈ m.primeFactors,
        (d z).factorization p = (d z').factorization p ∧ (σ p z ↔ σ p z') := by
      intro p hp
      have h₁ : (if σ p z then (d z).factorization p else m.factorization p - (d z).factorization p)
          = if σ p z' then (d z').factorization p
            else m.factorization p - (d z').factorization p := congrFun (congrFun hΦ p) hp
      have h₂ := hfac z hz p
      have h₃ := hfac z' hz' p
      by_cases hs : σ p z <;> by_cases hs' : σ p z'
      · rw [ite_eq_left hs, ite_eq_left hs'] at h₁
        exact ⟨h₁, iff_of_true hs hs'⟩
      · rw [ite_eq_left hs, ite_eq_right hs'] at h₁
        have := hσ z' p hs'
        omega
      · rw [ite_eq_right hs, ite_eq_left hs'] at h₁
        have := hσ z p hs
        omega
      · rw [ite_eq_right hs, ite_eq_right hs'] at h₁
        exact ⟨by omega, iff_of_false hs hs'⟩
    have hdd : d z = d z' := by
      refine Nat.eq_of_factorization_eq (hd z hz) (hd z' hz') fun p => ?_
      by_cases hp : p ∈ m.primeFactors
      · exact (hdec p hp).1
      · rw [(hzero z hz p hp).1, (hzero z' hz' p hp).1]
    have hnn : n z = n z' := by
      have h₁ := hmd z hz
      rw [hdd, hmd z' hz'] at h₁
      exact (Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero (hd z' hz')) 2) h₁).symm
    obtain ⟨hw₁, hw₂⟩ := hw (d z) z hz rfl
    have hall : ∀ p : ℕ, p.Prime →
        (p : ℤ) ^ crossExp p ((n z).factorization p) ∣ x₁ z * y₁ z' - x₁ z' * y₁ z := by
      intro p hp
      refine prime_pow_dvd_cross_of_iff hD (hcop z hz) (hcop z' hz') hw₁ (hnorm z hz)
        ((hnorm z' hz').trans (by rw [hnn])) hw₂ hp
        (by exact_mod_cast Nat.ordProj_dvd (n z) p) ?_
      by_cases hpm : p ∈ m.primeFactors
      · have h₁ : σ p z ↔ σ p z' := (hdec p hpm).2
        simp only [σ] at h₁
        rwa [← hdd, ← hnn] at h₁
      · simp [(hzero z hz p hpm).2, crossExp]
    obtain ⟨c, hc⟩ := natCast_dvd_two_mul (hn z hz) hall
    refine ⟨c, ?_⟩
    rw [hx z hz, hy z hz, hx z' hz', hy z' hz', ← hdd, hmd z hz]
    push_cast
    linear_combination (d z : ℤ) ^ 2 * hc
  -- At a prime dividing `D` the exponent is forced.
  have hram : ∀ z ∈ S, ∀ p ∈ T, ∀ hp : p ∈ m.primeFactors,
      Φ z p hp = m.factorization p / 2 := by
    intro z hz p hpT hp
    obtain ⟨hpp, hpD⟩ := hT p hpT
    have hle :=
      factorization_le_one_of_prime_dvd hD (hn z hz) (hcop z hz) (hnorm z hz) hpp hpD
    have hσz : σ p z := by
      rcases Nat.eq_zero_or_pos ((n z).factorization p) with h0 | h0
      · simp [σ, h0, crossExp]
      · have he1 : (n z).factorization p = 1 := by omega
        rcases eq_or_ne p 2 with rfl | hp2
        · simp [σ, he1, crossExp]
        · obtain ⟨hw₁, hw₂⟩ := hw (d z) z hz rfl
          have hpn : (p : ℤ) ∣ ((n z : ℕ) : ℤ) :=
            Int.natCast_dvd_natCast.2 (Nat.dvd_of_factorization_pos (by omega))
          have hx := dvd_fst_of_prime_dvd (hnorm z hz) hpp hpD hpn
          have hwx := dvd_fst_of_prime_dvd hw₂ hpp hpD hpn
          simp only [σ, crossExp, ite_eq_right hp2, he1, pow_one]
          exact dvd_sub (hx.mul_right _) (hwx.mul_right _)
    have h₁ := hfac z hz p
    simp only [Φ, ite_eq_left hσz]
    omega
  set U : ℕ → Finset ℕ := fun p =>
    if p ∈ T then {m.factorization p / 2} else range (m.factorization p + 1) with hU
  have hmaps : ∀ z ∈ S, Φ z ∈ m.primeFactors.pi U := by
    intro z hz
    refine Finset.mem_pi.2 fun p hp => ?_
    simp only [hU]
    split_ifs with hpT
    · rw [hram z hz p hpT hp]
      exact mem_singleton_self _
    · refine mem_range.2 ?_
      have h₁ := hfac z hz p
      simp only [Φ]
      split_ifs <;> omega
  refine (card_le_mul_card_image_of_maps_to hmaps 6 fun a _ => ?_).trans_eq ?_
  · rcases (S.filter fun z => Φ z = a).eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
    · simp [he]
    · rw [mem_filter] at hz₀
      refine card_le_six_of_dvd_cross hD0 hm (hS z₀ hz₀.1) _ fun z hz => ?_
      rw [mem_filter] at hz
      exact ⟨hS z hz.1, hkey z₀ hz₀.1 z hz.1 (hz₀.2.trans hz.2.symm)⟩
  · rw [Finset.card_pi, Finset.sdiff_eq_filter, Finset.prod_filter]
    refine congrArg (6 * ·) (Finset.prod_congr rfl fun p _ => ?_)
    by_cases hpT : p ∈ T <;> simp [hU, hpT]

/-- **Divisor bound in an imaginary quadratic order, refined at the ramified primes.**
$x^2 + D y^2 = m$ has at most $6 \prod_{p \notin T} (v_p(m) + 1)$ integer solutions, for any
set $T$ of primes exactly dividing $D$. Write $D = b^2 a$ with $a$ squarefree; then
$(x, y) \mapsto (x, b y)$ maps the solutions injectively to solutions of $x^2 + a y^2 = m$,
and every $p \in T$ divides $a$, so `card_le_six_mul_prod` applies. -/
lemma ncard_norm_eq_le_prod (D m : ℕ) (hD : 0 < D) (hm : 0 < m) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ p ∣ D ∧ ¬ p ^ 2 ∣ D) :
    {z : ℤ√(-(D : ℤ)) | z.norm = (m : ℤ)}.ncard ≤
      6 * ∏ p ∈ m.primeFactors \ T, (m.factorization p + 1) := by
  classical
  have hfin := finite_setOf_norm_eq D hD m
  obtain ⟨b, a, rfl, ha⟩ := exists_sq_mul_squarefree D
  have hb : (b : ℤ) ≠ 0 := by
    rintro hb
    simp [Int.natCast_eq_zero.1 hb] at hD
  have hinj : Function.Injective fun z : ℤ√(-((b ^ 2 * a : ℕ) : ℤ)) => (z.re, (b : ℤ) * z.im) := by
    intro z z' hzz'
    simp only [Prod.mk.injEq] at hzz'
    exact Zsqrtd.ext hzz'.1 (mul_left_cancel₀ hb hzz'.2)
  rw [Set.ncard_eq_toFinset_card _ hfin, ← card_image_of_injective _ hinj]
  refine card_le_six_mul_prod ha hm _ (fun u hu => ?_) T fun p hp => ?_
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 hu
    have hz' : z.norm = m := by simpa using hz
    rw [Zsqrtd.norm_def] at hz'
    push_cast at hz' ⊢
    linear_combination hz'
  · obtain ⟨hpp, hpD, hpD2⟩ := hT p hp
    refine ⟨hpp, ?_⟩
    have hpb : ¬ p ∣ b := fun h => hpD2 (Dvd.dvd.mul_right (pow_dvd_pow_of_dvd h 2) a)
    exact (hpp.dvd_mul.1 hpD).resolve_left fun h => hpb (hpp.dvd_of_dvd_pow h)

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

/-- The part $W$ of $y_1 y_2$ that is coprime to $m$, for squarefree $y_1, y_2$. -/
def coprimePart (m : ℕ) (y : ℕ × ℕ) : ℕ := y.1 / y.1.gcd m * (y.2 / y.2.gcd m)

/-! #### Radicals, admissible pairs and their local count -/

/-- The product of the primes $p$ with $p^k \mid n$. A squarefree $h$ divides it exactly
when $h^k \mid n$. -/
def powRad (k n : ℕ) : ℕ := ∏ p ∈ {p ∈ n.primeFactors | k ≤ n.factorization p}, p

lemma prime_of_mem_powRadSupport {k n p : ℕ}
    (hp : p ∈ {p ∈ n.primeFactors | k ≤ n.factorization p}) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1

lemma powRad_ne_zero (k n : ℕ) : powRad k n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _p hp => (prime_of_mem_powRadSupport hp).ne_zero

/-- The factorisation of a product of distinct primes. -/
lemma factorization_prod_primes {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) (p : ℕ) :
    (∏ q ∈ t, q).factorization p = if p ∈ t then 1 else 0 := by
  classical
  rw [Nat.factorization_prod fun q hq => (ht q hq).ne_zero, Finset.sum_apply']
  rw [Finset.sum_congr rfl fun q hq => by
    rw [(ht q hq).factorization, Finsupp.single_apply], Finset.sum_ite_eq']

lemma primeFactors_powRad (k n : ℕ) :
    (powRad k n).primeFactors = {p ∈ n.primeFactors | k ≤ n.factorization p} :=
  Nat.primeFactors_prod fun _p hp => prime_of_mem_powRadSupport hp

lemma primeFactors_powRad_subset (k n : ℕ) : (powRad k n).primeFactors ⊆ n.primeFactors := by
  rw [primeFactors_powRad]
  exact filter_subset _ _

lemma mem_primeFactors_powRad {k n p : ℕ} :
    p ∈ (powRad k n).primeFactors ↔ p ∈ n.primeFactors ∧ k ≤ n.factorization p := by
  rw [primeFactors_powRad, mem_filter]

lemma factorization_powRad (k n p : ℕ) :
    (powRad k n).factorization p =
      if p ∈ n.primeFactors ∧ k ≤ n.factorization p then 1 else 0 := by
  classical
  rw [powRad, factorization_prod_primes fun _q hq => prime_of_mem_powRadSupport hq]
  simp [mem_filter]

lemma squarefree_powRad (k n : ℕ) : Squarefree (powRad k n) :=
  Nat.squarefree_of_factorization_le_one (powRad_ne_zero k n) fun p => by
    rw [factorization_powRad]
    split_ifs <;> omega

/-- A squarefree $g$ all of whose primes $p$ satisfy $p^k \mid n$ divides `powRad k n`. -/
lemma dvd_powRad_of_forall_prime {g n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) (hg : Squarefree g)
    (h : ∀ p : ℕ, p.Prime → p ∣ g → p ^ k ∣ n) : g ∣ powRad k n := by
  rw [← Nat.factorization_le_iff_dvd hg.ne_zero (powRad_ne_zero k n)]
  intro p
  rcases Nat.eq_zero_or_pos (g.factorization p) with h0 | hpos
  · simp [h0]
  have hp : p.Prime := Nat.prime_of_mem_primeFactors
    (Nat.support_factorization g ▸ Finsupp.mem_support_iff.2 hpos.ne')
  have hpn : p ^ k ∣ n := h p hp (Nat.dvd_of_factorization_pos hpos.ne')
  have hmem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp, dvd_trans (dvd_pow_self p hk) hpn, hn⟩
  rw [factorization_powRad]
  split_ifs with hc
  · exact hg.natFactorization_le_one p
  · exact absurd ⟨hmem, (Nat.Prime.pow_dvd_iff_le_factorization hp hn).1 hpn⟩ hc

/-- If $p$ divides $y_1$ and $n$, and $x_1^2 y_1^3 + x_2^2 y_2^3 = n$, then $p^2 \mid n$.
Indeed $p^3$ divides $x_1^2 y_1^3$, so $p$ divides $x_2^2 y_2^3$, and then $p^2$ does:
either $p \mid y_2$, and $p^3 \mid y_2^3$, or $p \mid x_2$, and $p^2 \mid x_2^2$. -/
lemma sq_dvd_of_prime_dvd {p x₁ y₁ x₂ y₂ n : ℕ} (hp : p.Prime) (hpy : p ∣ y₁) (hpn : p ∣ n)
    (h : x₁ ^ 2 * y₁ ^ 3 + x₂ ^ 2 * y₂ ^ 3 = n) : p ^ 2 ∣ n := by
  have h₁ : p ^ 2 ∣ x₁ ^ 2 * y₁ ^ 3 :=
    dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow p (by norm_num))
      (pow_dvd_pow_of_dvd hpy 3)) _
  have h₂ : p ∣ x₂ ^ 2 * y₂ ^ 3 := by
    have hpn' : p ∣ x₁ ^ 2 * y₁ ^ 3 + x₂ ^ 2 * y₂ ^ 3 := by rw [h]; exact hpn
    exact (Nat.dvd_add_right (dvd_trans (dvd_pow_self p two_ne_zero) h₁)).mp hpn'
  have h₃ : p ^ 2 ∣ x₂ ^ 2 * y₂ ^ 3 := by
    rcases (Nat.Prime.dvd_mul hp).1 h₂ with hx | hy
    · exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hx) 2) _
    · exact Dvd.dvd.mul_left (dvd_trans (pow_dvd_pow p (by norm_num))
        (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hy) 3)) _
  rw [← h]
  exact Nat.dvd_add h₁ h₃

/-- If $p$ divides both $y_1$ and $y_2$, then $p^3$ divides $n$: it divides $y_i^3$, hence
both summands. -/
lemma cube_dvd_of_prime_dvd {p x₁ y₁ x₂ y₂ n : ℕ} (h₁ : p ∣ y₁) (h₂ : p ∣ y₂)
    (h : x₁ ^ 2 * y₁ ^ 3 + x₂ ^ 2 * y₂ ^ 3 = n) : p ^ 3 ∣ n := by
  rw [← h]
  exact Nat.dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h₁ 3) _)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h₂ 3) _)

/-- **The divisibility a solution forces.** If $x_1^2 y_1^3 + x_2^2 y_2^3 = n$ with $y_1$
squarefree, then $\gcd(y_1, n)$ divides `powRad 2 n`. -/
lemma gcd_dvd_powRad_two {x₁ y₁ x₂ y₂ n : ℕ} (hn : n ≠ 0) (hs : Squarefree y₁)
    (h : x₁ ^ 2 * y₁ ^ 3 + x₂ ^ 2 * y₂ ^ 3 = n) : y₁.gcd n ∣ powRad 2 n :=
  dvd_powRad_of_forall_prime hn two_ne_zero (hs.squarefree_of_dvd (Nat.gcd_dvd_left _ _))
    fun _p hp hpg => sq_dvd_of_prime_dvd hp (hpg.trans (Nat.gcd_dvd_left _ _))
      (hpg.trans (Nat.gcd_dvd_right _ _)) h

/-! ##### Divisors of a squarefree number as subsets of its primes -/

lemma sum_divisors_eq_sum_powerset {R : ℕ} (hR : Squarefree R) (F : ℕ → ℝ) :
    ∑ h ∈ R.divisors, F h = ∑ t ∈ R.primeFactors.powerset, F (∏ p ∈ t, p) := by
  classical
  refine Finset.sum_nbij' (i := fun h => h.primeFactors) (j := fun t => ∏ p ∈ t, p)
    ?_ ?_ ?_ ?_ ?_
  · intro h hh
    exact mem_powerset.2 (Nat.primeFactors_mono (Nat.mem_divisors.1 hh).1 hR.ne_zero)
  · intro t ht
    refine Nat.mem_divisors.2 ⟨?_, hR.ne_zero⟩
    have := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (mem_powerset.1 ht)
    rwa [Nat.prod_primeFactors_of_squarefree hR] at this
  · intro h hh
    exact Nat.prod_primeFactors_of_squarefree
      (hR.squarefree_of_dvd (Nat.mem_divisors.1 hh).1)
  · intro t ht
    exact Nat.primeFactors_prod fun p hp =>
      Nat.prime_of_mem_primeFactors (mem_powerset.1 ht hp)
  · intro h hh
    rw [Nat.prod_primeFactors_of_squarefree (hR.squarefree_of_dvd (Nat.mem_divisors.1 hh).1)]

/-- A squarefree `m` all of whose primes divide `k` divides `k`. -/
lemma dvd_of_squarefree_of_forall_prime {m k : ℕ} (hm : Squarefree m) (hk : k ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ k) : m ∣ k := by
  rw [← Nat.factorization_le_iff_dvd hm.ne_zero hk]
  intro p
  rcases Nat.eq_zero_or_pos (m.factorization p) with h0 | hpos
  · simp [h0]
  have hp : p.Prime := Nat.prime_of_mem_primeFactors
    (Nat.support_factorization m ▸ Finsupp.mem_support_iff.2 hpos.ne')
  have hdvd : p ^ 1 ∣ k := by
    simpa using h p hp (Nat.dvd_of_factorization_pos hpos.ne')
  calc m.factorization p ≤ 1 := hm.natFactorization_le_one p
    _ ≤ k.factorization p := (Nat.Prime.pow_dvd_iff_le_factorization hp hk).1 hdvd

/-- If `p` divides `y₁` and `n` but not `y₂`, then it divides `x₂`: it divides
`x₂ ^ 2 * y₂ ^ 3` but not `y₂`. -/
lemma dvd_snd_of_prime_dvd {p x₁ y₁ x₂ y₂ n : ℕ} (hp : p.Prime) (hpy : p ∣ y₁) (hpn : p ∣ n)
    (hny : ¬ p ∣ y₂) (h : x₁ ^ 2 * y₁ ^ 3 + x₂ ^ 2 * y₂ ^ 3 = n) : p ∣ x₂ := by
  have h₁ : p ∣ x₁ ^ 2 * y₁ ^ 3 :=
    dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self p three_ne_zero) (pow_dvd_pow_of_dvd hpy 3)) _
  have h₂ : p ∣ x₂ ^ 2 * y₂ ^ 3 := by
    have hpn' : p ∣ x₁ ^ 2 * y₁ ^ 3 + x₂ ^ 2 * y₂ ^ 3 := by rw [h]; exact hpn
    exact (Nat.dvd_add_right h₁).mp hpn'
  rcases (Nat.Prime.dvd_mul hp).1 h₂ with hx | hy
  · exact hp.dvd_of_dvd_pow hx
  · exact absurd (hp.dvd_of_dvd_pow hy) hny

/-- The factorisation of a squarefree number is the indicator of its primes. -/
lemma factorization_of_squarefree {a : ℕ} (ha : Squarefree a) (p : ℕ) :
    a.factorization p = if p ∈ a.primeFactors then 1 else 0 := by
  classical
  rw [← Nat.support_factorization]
  split_ifs with hp
  · exact le_antisymm (ha.natFactorization_le_one p)
      (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hp))
  · exact Finsupp.notMem_support_iff.1 hp

/-- The divisor count of `m / q`, as a product over the primes of `m`. -/
lemma card_divisors_div {m q : ℕ} (hm : m ≠ 0) (hq : q ∣ m) :
    #(m / q).divisors = ∏ p ∈ m.primeFactors, (m.factorization p - q.factorization p + 1) := by
  classical
  have hq0 : q ≠ 0 := by rintro rfl; exact hm (Nat.eq_zero_of_zero_dvd hq)
  have hmq : m / q ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hq)
    (Nat.pos_of_ne_zero hq0)).ne'
  have hfac : ∀ p, (m / q).factorization p = m.factorization p - q.factorization p := fun p => by
    rw [Nat.factorization_div hq]; simp
  rw [Nat.card_divisors hmq]
  calc ∏ p ∈ (m / q).primeFactors, ((m / q).factorization p + 1)
      = ∏ p ∈ (m / q).primeFactors, (m.factorization p - q.factorization p + 1) :=
        Finset.prod_congr rfl fun p _ => by rw [hfac p]
    _ = ∏ p ∈ m.primeFactors, (m.factorization p - q.factorization p + 1) := by
        refine Finset.prod_subset (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hq) hm) fun p _ hp' => ?_
        rw [← hfac p, ← Nat.support_factorization] at *
        rw [Finsupp.notMem_support_iff.1 hp', Nat.zero_add]

/-! ##### The coprime radical and the sublattice conductor -/

/-- The product of the primes of `a` that do not divide `b`. -/
def coprimeRad (a b : ℕ) : ℕ := ∏ p ∈ a.primeFactors \ b.primeFactors, p

lemma prime_of_mem_sdiff_primeFactors {a b p : ℕ} (hp : p ∈ a.primeFactors \ b.primeFactors) :
    p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.1 hp).1

lemma coprimeRad_ne_zero (a b : ℕ) : coprimeRad a b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _p hp => (prime_of_mem_sdiff_primeFactors hp).ne_zero

lemma primeFactors_coprimeRad (a b : ℕ) :
    (coprimeRad a b).primeFactors = a.primeFactors \ b.primeFactors :=
  Nat.primeFactors_prod fun _p hp => prime_of_mem_sdiff_primeFactors hp

lemma factorization_coprimeRad (a b p : ℕ) :
    (coprimeRad a b).factorization p =
      if p ∈ a.primeFactors ∧ p ∉ b.primeFactors then 1 else 0 := by
  classical
  rw [coprimeRad, factorization_prod_primes fun _q hq => prime_of_mem_sdiff_primeFactors hq]
  simp [Finset.mem_sdiff]

lemma squarefree_coprimeRad (a b : ℕ) : Squarefree (coprimeRad a b) :=
  Nat.squarefree_of_factorization_le_one (coprimeRad_ne_zero a b) fun p => by
    rw [factorization_coprimeRad]
    split_ifs <;> omega

/-- `coprimeRad a b` divides a squarefree `a`. -/
lemma coprimeRad_dvd {a : ℕ} (ha : Squarefree a) (b : ℕ) : coprimeRad a b ∣ a := by
  refine dvd_of_squarefree_of_forall_prime (squarefree_coprimeRad a b) ha.ne_zero
    fun p hp hpd => ?_
  have := (primeFactors_coprimeRad a b) ▸
    Nat.mem_primeFactors.2 ⟨hp, hpd, coprimeRad_ne_zero a b⟩
  exact Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.1 this).1

lemma coprime_coprimeRad (a b : ℕ) : Nat.Coprime (coprimeRad a b) (coprimeRad b a) := by
  rw [← Nat.disjoint_primeFactors (coprimeRad_ne_zero a b) (coprimeRad_ne_zero b a),
    primeFactors_coprimeRad, primeFactors_coprimeRad]
  exact disjoint_sdiff_sdiff

/-- The conductor of the sublattice attached to a pair: the product of the primes dividing
exactly one of the two entries. -/
def genusRad (a b : ℕ) : ℕ := coprimeRad a b * coprimeRad b a

/-- The rescaled modulus `a * n / genusRad a b ^ 2`. -/
def genusMod (n a b : ℕ) : ℕ := a * n / genusRad a b ^ 2

lemma genusRad_ne_zero (a b : ℕ) : genusRad a b ≠ 0 :=
  mul_ne_zero (coprimeRad_ne_zero _ _) (coprimeRad_ne_zero _ _)

lemma factorization_genusRad (a b p : ℕ) :
    (genusRad a b).factorization p =
      (if p ∈ a.primeFactors ∧ p ∉ b.primeFactors then 1 else 0) +
      (if p ∈ b.primeFactors ∧ p ∉ a.primeFactors then 1 else 0) := by
  rw [genusRad, Nat.factorization_mul (coprimeRad_ne_zero _ _) (coprimeRad_ne_zero _ _),
    Finsupp.add_apply, factorization_coprimeRad, factorization_coprimeRad]

lemma two_le_factorization_of_dvd_powRad {n a p : ℕ} (ha : a ∣ powRad 2 n)
    (hp : p ∈ a.primeFactors) : 2 ≤ n.factorization p :=
  (mem_primeFactors_powRad.1 (Nat.primeFactors_mono ha (powRad_ne_zero 2 n) hp)).2

/-- The square of the conductor divides `a * n`. -/
lemma sq_genusRad_dvd {n a b : ℕ} (hn : n ≠ 0) (h₁ : a ∣ powRad 2 n)
    (h₂ : b ∣ powRad 2 n) : genusRad a b ^ 2 ∣ a * n := by
  classical
  have hq1 : a ≠ 0 := by
    rintro h0
    exact powRad_ne_zero 2 n (Nat.eq_zero_of_zero_dvd (h0 ▸ h₁))
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 (genusRad_ne_zero a b))
    (mul_ne_zero hq1 hn)]
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, factorization_genusRad,
    Nat.factorization_mul hq1 hn, Finsupp.add_apply,
    factorization_of_squarefree ((squarefree_powRad 2 n).squarefree_of_dvd h₁)]
  by_cases hp1 : p ∈ a.primeFactors <;> by_cases hp2 : p ∈ b.primeFactors
  · rw [ite_eq_right fun h => h.2 hp2, ite_eq_right fun h => h.2 hp1, ite_eq_left hp1]
    omega
  · have := two_le_factorization_of_dvd_powRad h₁ hp1
    rw [ite_eq_left ⟨hp1, hp2⟩, ite_eq_right fun h => hp2 h.1, ite_eq_left hp1]
    omega
  · have := two_le_factorization_of_dvd_powRad h₂ hp2
    rw [ite_eq_right fun h => hp1 h.1, ite_eq_left ⟨hp2, hp1⟩, ite_eq_right hp1]
    omega
  · rw [ite_eq_right fun h => hp1 h.1, ite_eq_right fun h => hp2 h.1, ite_eq_right hp1]
    omega

lemma mul_genusMod {n a b : ℕ} (hn : n ≠ 0) (h₁ : a ∣ powRad 2 n)
    (h₂ : b ∣ powRad 2 n) : genusRad a b ^ 2 * genusMod n a b = a * n :=
  Nat.mul_div_cancel' (sq_genusRad_dvd hn h₁ h₂)

/-- A prime dividing `gcd(y₂, n)` but not `gcd(y₁, n)` divides `x₁`. Hence the part of
`gcd(y₂, n)` coprime to `gcd(y₁, n)` divides `x₁`. -/
lemma coprimeRad_gcd_dvd {x₁ y₁ x₂ y₂ n : ℕ} (hx₁ : x₁ ≠ 0) (hn : n ≠ 0)
    (h : x₁ ^ 2 * y₁ ^ 3 + x₂ ^ 2 * y₂ ^ 3 = n) :
    coprimeRad (y₂.gcd n) (y₁.gcd n) ∣ x₁ := by
  refine dvd_of_squarefree_of_forall_prime (squarefree_coprimeRad _ _) hx₁ fun p hp hpd => ?_
  have hmem : p ∈ (y₂.gcd n).primeFactors \ (y₁.gcd n).primeFactors := by
    rw [← primeFactors_coprimeRad]
    exact Nat.mem_primeFactors.2 ⟨hp, hpd, coprimeRad_ne_zero _ _⟩
  rw [Finset.mem_sdiff] at hmem
  have hg₂ : p ∣ y₂.gcd n := Nat.dvd_of_mem_primeFactors hmem.1
  have hpn : p ∣ n := hg₂.trans (Nat.gcd_dvd_right _ _)
  have hny₁ : ¬ p ∣ y₁ := fun hy => hmem.2 (Nat.mem_primeFactors.2
    ⟨hp, Nat.dvd_gcd hy hpn, Nat.gcd_ne_zero_right hn⟩)
  exact dvd_snd_of_prime_dvd (x₁ := x₂) hp (hg₂.trans (Nat.gcd_dvd_left _ _)) hpn hny₁
    (by rw [← h]; ring)

/-- The conductor divides `y₁ ^ 2 * x₁`: its first factor divides `y₁`, its second `x₁`. -/
lemma genusRad_dvd_sq_mul {x₁ y₁ x₂ y₂ n : ℕ} (hx₁ : x₁ ≠ 0) (hn : n ≠ 0)
    (hs₁ : Squarefree y₁) (h : x₁ ^ 2 * y₁ ^ 3 + x₂ ^ 2 * y₂ ^ 3 = n) :
    genusRad (y₁.gcd n) (y₂.gcd n) ∣ y₁ ^ 2 * x₁ := by
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_coprimeRad _ _) ?_ ?_
  · exact dvd_mul_of_dvd_left (((coprimeRad_dvd (hs₁.squarefree_of_dvd
      (Nat.gcd_dvd_left _ _)) _).trans (Nat.gcd_dvd_left _ _)).trans
      (dvd_pow_self y₁ two_ne_zero)) x₁
  · exact Dvd.dvd.mul_left (coprimeRad_gcd_dvd hx₁ hn h) _

/-- The conductor divides `y₂ * x₂`: its first factor divides `x₂`, its second `y₂`. -/
lemma genusRad_dvd_mul {x₁ y₁ x₂ y₂ n : ℕ} (hx₂ : x₂ ≠ 0) (hn : n ≠ 0)
    (hs₂ : Squarefree y₂) (h : x₁ ^ 2 * y₁ ^ 3 + x₂ ^ 2 * y₂ ^ 3 = n) :
    genusRad (y₁.gcd n) (y₂.gcd n) ∣ y₂ * x₂ := by
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_coprimeRad _ _) ?_ ?_
  · exact Dvd.dvd.mul_left (coprimeRad_gcd_dvd (x₂ := x₁) hx₂ hn (by rw [← h]; ring)) _
  · exact dvd_mul_of_dvd_left ((coprimeRad_dvd (hs₂.squarefree_of_dvd
      (Nat.gcd_dvd_left _ _)) _).trans (Nat.gcd_dvd_left _ _)) x₂

/-! ##### Expanding a sum over pairs of subsets -/

/-- A prime outside the prime factors of `m` has valuation `0`. -/
lemma factorization_eq_zero_of_notMem {m p : ℕ} (hp : p ∉ m.primeFactors) :
    m.factorization p = 0 := by
  rw [← Nat.support_factorization] at hp
  exact Finsupp.notMem_support_iff.1 hp

/-- A divisor count restricted away from a set of primes is multiplicative on coprime
factors. -/
lemma prod_sdiff_factorization_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : Nat.Coprime a b) (T : Finset ℕ) :
    ∏ p ∈ (a * b).primeFactors \ T, ((a * b).factorization p + 1)
      = (∏ p ∈ a.primeFactors \ T, (a.factorization p + 1))
        * ∏ p ∈ b.primeFactors \ T, (b.factorization p + 1) := by
  classical
  have hdisj : Disjoint a.primeFactors b.primeFactors := hab.disjoint_primeFactors
  rw [Nat.primeFactors_mul ha hb, Finset.union_sdiff_distrib,
    Finset.prod_union (hdisj.mono Finset.sdiff_subset Finset.sdiff_subset)]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p hp => ?_)
    (Finset.prod_congr rfl fun p hp => ?_)
  · rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      factorization_eq_zero_of_notMem (Finset.disjoint_left.1 hdisj (Finset.mem_sdiff.1 hp).1),
      add_zero]
  · rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      factorization_eq_zero_of_notMem
        (Finset.disjoint_right.1 hdisj (Finset.mem_sdiff.1 hp).1), zero_add]

/-- Dropping primes from the index only shrinks the restricted divisor count. -/
lemma prod_sdiff_le_card_divisors {m : ℕ} (hm : m ≠ 0) (T : Finset ℕ) :
    ∏ p ∈ m.primeFactors \ T, (m.factorization p + 1) ≤ #m.divisors := by
  have hcard : #m.divisors = ∏ p ∈ m.primeFactors, (m.factorization p + 1) := by
    rw [Nat.card_divisors hm, ← Nat.support_factorization]
  rw [hcard]
  exact Finset.prod_le_prod_of_subset_of_one_le Finset.sdiff_subset
    fun p _ _ => Nat.le_add_left 1 _

/-- A prime divides the conductor exactly when it divides one of the two entries but not
the other. -/
lemma mem_primeFactors_genusRad {a b p : ℕ} :
    p ∈ (genusRad a b).primeFactors ↔
      (p ∈ a.primeFactors ∧ p ∉ b.primeFactors) ∨
        (p ∈ b.primeFactors ∧ p ∉ a.primeFactors) := by
  rw [genusRad, Nat.primeFactors_mul (coprimeRad_ne_zero _ _) (coprimeRad_ne_zero _ _),
    Finset.mem_union, primeFactors_coprimeRad, primeFactors_coprimeRad, Finset.mem_sdiff,
    Finset.mem_sdiff]

/-- **The unramified divisor count of the rescaled modulus.** The primes dividing the
conductor ramify in $\mathbb{Z}[\sqrt{-y_1y_2}]$ and contribute a factor $1$; the others
contribute $v_p(M') + 1$, where $v_p(M') = v_p(n) + v_p(a)$. -/
def genusUnram (n a b : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors \ (genusRad a b).primeFactors,
    (n.factorization p + (if p ∈ a.primeFactors then 1 else 0) + 1)

lemma genusUnram_eq_prod (n a b : ℕ) :
    genusUnram n a b = ∏ p ∈ n.primeFactors,
      (if p ∈ (genusRad a b).primeFactors then 1
        else n.factorization p + (if p ∈ a.primeFactors then 1 else 0) + 1) := by
  classical
  rw [genusUnram, Finset.sdiff_eq_filter, Finset.prod_filter]
  simp only [ite_not]

/-- `genusUnram` counts the divisors of the rescaled modulus supported away from the
conductor. -/
lemma prod_genusMod_eq_genusUnram {n a b : ℕ} (hn : n ≠ 0) (h₁ : a ∣ powRad 2 n)
    (h₂ : b ∣ powRad 2 n) :
    ∏ p ∈ (genusMod n a b).primeFactors \ (genusRad a b).primeFactors,
      ((genusMod n a b).factorization p + 1) = genusUnram n a b := by
  classical
  have hq1 : a ≠ 0 := by
    rintro h0
    exact powRad_ne_zero 2 n (Nat.eq_zero_of_zero_dvd (h0 ▸ h₁))
  have ha : Squarefree a := (squarefree_powRad 2 n).squarefree_of_dvd h₁
  have hasub : a.primeFactors ⊆ n.primeFactors :=
    (Nat.primeFactors_mono h₁ (powRad_ne_zero 2 n)).trans (primeFactors_powRad_subset 2 n)
  have hmul := mul_genusMod hn h₁ h₂
  have hM0 : genusMod n a b ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hmul
    exact mul_ne_zero hq1 hn hmul.symm
  have hmem : ∀ m p : ℕ, p ∈ m.primeFactors ↔ m.factorization p ≠ 0 := fun m p => by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  have hval : ∀ p ∉ (genusRad a b).primeFactors,
      (genusMod n a b).factorization p
        = n.factorization p + (if p ∈ a.primeFactors then 1 else 0) := by
    intro p hp
    have hH : (genusRad a b).factorization p = 0 := factorization_eq_zero_of_notMem hp
    have hfp := congrArg (fun m : ℕ => m.factorization p) hmul
    simp only [Nat.factorization_mul (pow_ne_zero 2 (genusRad_ne_zero a b)) hM0,
      Nat.factorization_mul hq1 hn, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul, hH, factorization_of_squarefree ha] at hfp
    omega
  have hpf : (genusMod n a b).primeFactors \ (genusRad a b).primeFactors
      = n.primeFactors \ (genusRad a b).primeFactors := by
    ext p
    by_cases hT : p ∈ (genusRad a b).primeFactors
    · simp [hT]
    · simp only [Finset.mem_sdiff, hT, not_false_iff, and_true]
      rw [hmem (genusMod n a b) p, hmem n p, hval p hT]
      constructor
      · intro h
        by_cases hpa : p ∈ a.primeFactors
        · exact (hmem n p).1 (hasub hpa)
        · rw [ite_eq_right hpa, add_zero] at h
          exact h
      · intro h
        split_ifs <;> omega
  rw [hpf, genusUnram]
  exact Finset.prod_congr rfl fun p hp => by rw [hval p (Finset.mem_sdiff.1 hp).2]

/-- A prime dividing the part of $\gcd(y_1, n)$ coprime to $\gcd(y_2, n)$ divides $y_1 y_2$
exactly once, so it ramifies in $\mathbb{Z}[\sqrt{-y_1y_2}]$. -/
lemma prime_dvd_mul_of_mem_coprimeRad {y₁ y₂ n : ℕ} (hs₁ : Squarefree y₁)
    (hs₂ : Squarefree y₂) {p : ℕ}
    (hp : p ∈ (coprimeRad (y₁.gcd n) (y₂.gcd n)).primeFactors) :
    p.Prime ∧ p ∣ y₁ * y₂ ∧ ¬ p ^ 2 ∣ y₁ * y₂ := by
  rw [primeFactors_coprimeRad, Finset.mem_sdiff] at hp
  obtain ⟨hp₁, hp₂⟩ := hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp₁
  have hd₁ : p ∣ y₁ := (Nat.dvd_of_mem_primeFactors hp₁).trans (Nat.gcd_dvd_left _ _)
  have hpn : p ∣ n := (Nat.dvd_of_mem_primeFactors hp₁).trans (Nat.gcd_dvd_right _ _)
  have hd₂ : ¬ p ∣ y₂ := fun h => hp₂ (Nat.mem_primeFactors.2
    ⟨hpp, Nat.dvd_gcd h hpn, fun h0 => hs₂.ne_zero (Nat.gcd_eq_zero_iff.1 h0).1⟩)
  refine ⟨hpp, hd₁.mul_right _, fun hsq => ?_⟩
  have hle : 2 ≤ (y₁ * y₂).factorization p :=
    (hpp.pow_dvd_iff_le_factorization (mul_ne_zero hs₁.ne_zero hs₂.ne_zero)).1 hsq
  rw [Nat.factorization_mul hs₁.ne_zero hs₂.ne_zero, Finsupp.add_apply,
    factorization_of_squarefree hs₁, factorization_of_squarefree hs₂,
    ite_eq_right fun h => hd₂ (Nat.dvd_of_mem_primeFactors h)] at hle
  split_ifs at hle <;> omega

/-- Every prime of the conductor divides $y_1 y_2$ exactly once. -/
lemma prime_dvd_mul_of_mem_primeFactors_genusRad {y₁ y₂ n : ℕ} (hs₁ : Squarefree y₁)
    (hs₂ : Squarefree y₂) {p : ℕ}
    (hp : p ∈ (genusRad (y₁.gcd n) (y₂.gcd n)).primeFactors) :
    p.Prime ∧ p ∣ y₁ * y₂ ∧ ¬ p ^ 2 ∣ y₁ * y₂ := by
  rcases mem_primeFactors_genusRad.1 hp with h | h
  · exact prime_dvd_mul_of_mem_coprimeRad hs₁ hs₂
      (by rw [primeFactors_coprimeRad, Finset.mem_sdiff]; exact h)
  · have h' := prime_dvd_mul_of_mem_coprimeRad hs₂ hs₁
      (by rw [primeFactors_coprimeRad, Finset.mem_sdiff]; exact h)
    rwa [mul_comm y₂ y₁] at h'

/-- **Expanding a sum over pairs of subsets.** If the summand is a product over `P` of a
local factor depending only on whether `p` lies in `t₁` and in `t₂`, and the three factors
other than `a` vanish outside `S`, then summing over all pairs of subsets of `S` gives the
product of the local sums. -/
lemma sum_sum_powerset_prod {P S : Finset ℕ} (hSP : S ⊆ P) (a b c d : ℕ → ℝ)
    (hb : ∀ p ∈ P, p ∉ S → b p = 0) (hc : ∀ p ∈ P, p ∉ S → c p = 0)
    (hd : ∀ p ∈ P, p ∉ S → d p = 0) :
    ∑ t₁ ∈ S.powerset, ∑ t₂ ∈ S.powerset,
        ∏ p ∈ P, (if p ∈ t₁ then (if p ∈ t₂ then d p else b p)
          else (if p ∈ t₂ then c p else a p))
      = ∏ p ∈ P, (a p + b p + c p + d p) := by
  classical
  have split : ∀ t : Finset ℕ, t ⊆ P → ∀ f g : ℕ → ℝ,
      ∏ p ∈ P, (if p ∈ t then f p else g p) = (∏ p ∈ t, f p) * ∏ p ∈ P \ t, g p := by
    intro t ht f g
    rw [← Finset.prod_sdiff ht, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun p hp => ite_eq_left_of_eq_true _ _ (eq_true hp)
    · exact Finset.prod_congr rfl fun p hp =>
        ite_eq_right_of_eq_false _ _ (eq_false (Finset.mem_sdiff.1 hp).2)
  have step : ∀ f g : ℕ → ℝ, (∀ p ∈ P, p ∉ S → f p = 0) →
      ∑ t ∈ S.powerset, ∏ p ∈ P, (if p ∈ t then f p else g p) = ∏ p ∈ P, (f p + g p) := by
    intro f g hf
    calc ∑ t ∈ S.powerset, ∏ p ∈ P, (if p ∈ t then f p else g p)
        = ∑ t ∈ P.powerset, ∏ p ∈ P, (if p ∈ t then f p else g p) := by
          refine Finset.sum_subset (Finset.powerset_mono.2 hSP) fun t ht hts => ?_
          obtain ⟨p, hpt, hpS⟩ := Finset.not_subset.1 fun hsub => hts (mem_powerset.2 hsub)
          rw [split t (mem_powerset.1 ht) f g,
            Finset.prod_eq_zero hpt (hf p (mem_powerset.1 ht hpt) hpS), zero_mul]
      _ = ∑ t ∈ P.powerset, (∏ p ∈ t, f p) * ∏ p ∈ P \ t, g p :=
          Finset.sum_congr rfl fun t ht => split t (mem_powerset.1 ht) f g
      _ = ∏ p ∈ P, (f p + g p) := (Finset.prod_add f g P).symm
  calc ∑ t₁ ∈ S.powerset, ∑ t₂ ∈ S.powerset,
        ∏ p ∈ P, (if p ∈ t₁ then (if p ∈ t₂ then d p else b p)
          else (if p ∈ t₂ then c p else a p))
      = ∑ t₁ ∈ S.powerset,
          ∏ p ∈ P, ((if p ∈ t₁ then d p else c p) + (if p ∈ t₁ then b p else a p)) := by
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [Finset.sum_congr rfl fun t₂ (_ : t₂ ∈ S.powerset) =>
          Finset.prod_congr rfl fun p (_ : p ∈ P) => by
            show (if p ∈ t₁ then (if p ∈ t₂ then d p else b p)
                else (if p ∈ t₂ then c p else a p))
              = (if p ∈ t₂ then (if p ∈ t₁ then d p else c p)
                else (if p ∈ t₁ then b p else a p))
            split_ifs <;> rfl]
        exact step _ _ fun p hp hpS => by
          rw [hc p hp hpS, hd p hp hpS]
          split_ifs <;> rfl
    _ = ∑ t₁ ∈ S.powerset, ∏ p ∈ P, (if p ∈ t₁ then d p + b p else c p + a p) :=
        Finset.sum_congr rfl fun t₁ _ => Finset.prod_congr rfl fun p _ => by
          split_ifs <;> rfl
    _ = ∏ p ∈ P, (d p + b p + (c p + a p)) :=
        step _ _ fun p hp hpS => by rw [hb p hp hpS, hd p hp hpS, add_zero]
    _ = ∏ p ∈ P, (a p + b p + c p + d p) := Finset.prod_congr rfl fun p _ => by ring

/-! ##### The admissible pairs and their weighted sum -/

/-- The pairs $(h_1, h_2)$ of divisors of `powRad 2 n` whose common primes $p$ all satisfy
$p^3 \mid n$. A solution contributes $(\gcd(y_1, n), \gcd(y_2, n))$. -/
def genusPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  {q ∈ (powRad 2 n).divisors ×ˢ (powRad 2 n).divisors |
    q.1.primeFactors ∩ q.2.primeFactors ⊆ (powRad 3 n).primeFactors}

/-- A solution gives an admissible pair: both gcds divide `powRad 2 n`, and a prime
dividing both divides $y_1$ and $y_2$, hence $n$ to the third power. -/
lemma mem_genusPairs_of_eq {x₁ y₁ x₂ y₂ n : ℕ} (hn : n ≠ 0) (hs₁ : Squarefree y₁)
    (hs₂ : Squarefree y₂) (heq : x₁ ^ 2 * y₁ ^ 3 + x₂ ^ 2 * y₂ ^ 3 = n) :
    (y₁.gcd n, y₂.gcd n) ∈ genusPairs n := by
  refine mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, ?_⟩
  · exact Nat.mem_divisors.2 ⟨gcd_dvd_powRad_two hn hs₁ heq, powRad_ne_zero 2 n⟩
  · exact Nat.mem_divisors.2 ⟨gcd_dvd_powRad_two hn hs₂ (by rw [add_comm]; exact heq),
      powRad_ne_zero 2 n⟩
  · intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_inter.1 hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp₁
    have hd₁ : p ∣ y₁ := (Nat.dvd_of_mem_primeFactors hp₁).trans (Nat.gcd_dvd_left _ _)
    have hd₂ : p ∣ y₂ := (Nat.dvd_of_mem_primeFactors hp₂).trans (Nat.gcd_dvd_left _ _)
    have hpn : p ^ 3 ∣ n := cube_dvd_of_prime_dvd hd₁ hd₂ heq
    exact mem_primeFactors_powRad.2
      ⟨Nat.mem_primeFactors.2 ⟨hpp, (dvd_pow_self p three_ne_zero).trans hpn, hn⟩,
        (Nat.Prime.pow_dvd_iff_le_factorization hpp hn).1 hpn⟩

/-- The local factor of the weighted pair sum at a prime with $n$-exponent $e$. The
admissible local pairs $(a, b)$ are $(0,0)$ always, $(1,0)$ and $(0,1)$ for $e \ge 2$, and
$(1,1)$ for $e \ge 3$. A pair with $a \ne b$ has $p$ dividing the conductor, so $p$ ramifies
in $\mathbb{Z}[\sqrt{-y_1y_2}]$ and contributes $1$; the other two contribute $e + a + 1$. -/
noncomputable def genusLocal (e : ℕ) : ℝ :=
  if 3 ≤ e then 2 * (e : ℝ) + 5 else if 2 ≤ e then 5 else (e : ℝ) + 1

lemma one_le_genusLocal (e : ℕ) : 1 ≤ genusLocal e := by
  rw [genusLocal]
  have h : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  split_ifs <;> linarith

lemma genusLocal_le_pow (e : ℕ) : genusLocal e ≤ Real.sqrt 5 ^ e := by
  have hs2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs24 : (223 / 100 : ℝ) ≤ Real.sqrt 5 := by nlinarith
  have key : ∀ e : ℕ, 3 ≤ e → 2 * (e : ℝ) + 5 ≤ Real.sqrt 5 ^ e := by
    intro e he
    induction e, he using Nat.le_induction with
    | base =>
        have h3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
          rw [pow_succ, hs2]
        rw [h3]
        push_cast
        nlinarith
    | succ k hk ih =>
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
        have h1 : (2 * (k : ℝ) + 5) * (223 / 100) ≤ Real.sqrt 5 ^ k * Real.sqrt 5 :=
          mul_le_mul ih hs24 (by norm_num) (by positivity)
        rw [pow_succ]
        push_cast
        linarith
  rw [genusLocal]
  split_ifs with h3 h2
  · exact key e h3
  · have he2 : e = 2 := by omega
    subst he2
    exact hs2.ge
  · have he1 : e ≤ 1 := by omega
    interval_cases e
    · norm_num
    · norm_num
      linarith

lemma genusLocal_le_linear (e : ℕ) : genusLocal e ≤ 1 + 4 * (e : ℝ) := by
  rw [genusLocal]
  split_ifs with h3 h2
  · have : (3 : ℝ) ≤ e := by exact_mod_cast h3
    linarith
  · have : (2 : ℝ) ≤ e := by exact_mod_cast h2
    linarith
  · have : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    linarith

/-- The local factor, split into the four local pairs. -/
lemma genusLocal_eq (e : ℕ) :
    (e : ℝ) + 1 + (if 2 ≤ e then (1 : ℝ) else 0) + (if 2 ≤ e then (1 : ℝ) else 0) +
      (if 3 ≤ e then (e : ℝ) + 2 else 0) = genusLocal e := by
  by_cases h3 : 3 ≤ e
  · have h2 : 2 ≤ e := by omega
    rw [ite_eq_left h2, ite_eq_left h3, genusLocal, ite_eq_left h3]
    ring
  · by_cases h2 : 2 ≤ e
    · have he : e = 2 := by omega
      subst he
      rw [genusLocal]
      norm_num
    · rw [ite_eq_right h2, ite_eq_right h3, genusLocal, ite_eq_right h3, ite_eq_right h2]
      ring

/-- **The weighted pair sum is multiplicative.** $\sum_{(h_1, h_2)} $ `genusUnram` factors
as $\prod_p L(e_p)$ with $L$ given by `genusLocal`. The pair condition and the weight are
both local, so expanding over pairs of subsets of the primes of `powRad 2 n`
(`sum_sum_powerset_prod`) evaluates the sum. -/
lemma sum_genusPairs_eq_prod (n : ℕ) :
    ∑ q ∈ genusPairs n, (genusUnram n q.1 q.2 : ℝ) =
      ∏ p ∈ n.primeFactors, genusLocal (n.factorization p) := by
  classical
  have hSsub : (powRad 2 n).primeFactors ⊆ n.primeFactors := primeFactors_powRad_subset 2 n
  have h32 : (powRad 3 n).primeFactors ⊆ (powRad 2 n).primeFactors := fun p hp =>
    mem_primeFactors_powRad.2 ⟨(mem_primeFactors_powRad.1 hp).1,
      le_trans (by norm_num) (mem_primeFactors_powRad.1 hp).2⟩
  have hS2 : ∀ p ∈ n.primeFactors,
      ((p ∈ (powRad 2 n).primeFactors) ↔ (2 ≤ n.factorization p)) := fun p hp =>
    ⟨fun h => (mem_primeFactors_powRad.1 h).2, fun h => mem_primeFactors_powRad.2 ⟨hp, h⟩⟩
  have hS3 : ∀ p ∈ n.primeFactors,
      ((p ∈ (powRad 3 n).primeFactors) ↔ (3 ≤ n.factorization p)) := fun p hp =>
    ⟨fun h => (mem_primeFactors_powRad.1 h).2, fun h => mem_primeFactors_powRad.2 ⟨hp, h⟩⟩
  have hprod : ∀ t ∈ (powRad 2 n).primeFactors.powerset, (∏ p ∈ t, p).primeFactors = t :=
    fun t ht => Nat.primeFactors_prod fun p hp =>
      Nat.prime_of_mem_primeFactors (hSsub (mem_powerset.1 ht hp))
  set A : ℕ → ℝ := fun p => (n.factorization p : ℝ) + 1 with hA
  set B : ℕ → ℝ := fun p =>
    if p ∈ (powRad 2 n).primeFactors then (1 : ℝ) else 0 with hB
  set D : ℕ → ℝ := fun p =>
    if p ∈ (powRad 3 n).primeFactors then (n.factorization p : ℝ) + 2 else 0 with hD
  have key : ∀ t₁ ∈ (powRad 2 n).primeFactors.powerset,
      ∀ t₂ ∈ (powRad 2 n).primeFactors.powerset,
      (if (∏ p ∈ t₁, p).primeFactors ∩ (∏ p ∈ t₂, p).primeFactors ⊆ (powRad 3 n).primeFactors
        then (genusUnram n (∏ p ∈ t₁, p) (∏ p ∈ t₂, p) : ℝ) else 0)
      = ∏ p ∈ n.primeFactors, (if p ∈ t₁ then (if p ∈ t₂ then D p else B p)
          else (if p ∈ t₂ then B p else A p)) := by
    intro t₁ ht₁ t₂ ht₂
    have hpf₁ := hprod t₁ ht₁
    have hpf₂ := hprod t₂ ht₂
    rw [hpf₁, hpf₂]
    by_cases hadm : t₁ ∩ t₂ ⊆ (powRad 3 n).primeFactors
    · rw [ite_eq_left hadm, genusUnram_eq_prod, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p _ => ?_
      simp only [mem_primeFactors_genusRad, hpf₁, hpf₂]
      by_cases hp1 : p ∈ t₁ <;> by_cases hp2 : p ∈ t₂
      · have hp3 : p ∈ (powRad 3 n).primeFactors := hadm (mem_inter.2 ⟨hp1, hp2⟩)
        have hv : (if (p ∈ t₁ ∧ p ∉ t₂) ∨ (p ∈ t₂ ∧ p ∉ t₁) then 1
            else n.factorization p + (if p ∈ t₁ then 1 else 0) + 1)
            = n.factorization p + 2 := by
          rw [ite_eq_right (by tauto), ite_eq_left hp1]
        rw [hv, ite_eq_left hp1, ite_eq_left hp2]
        simp only [hD]
        rw [ite_eq_left hp3]
        push_cast
        ring
      · have hv : (if (p ∈ t₁ ∧ p ∉ t₂) ∨ (p ∈ t₂ ∧ p ∉ t₁) then 1
            else n.factorization p + (if p ∈ t₁ then 1 else 0) + 1) = 1 :=
          ite_eq_left (Or.inl ⟨hp1, hp2⟩)
        rw [hv, ite_eq_left hp1, ite_eq_right hp2]
        simp only [hB]
        rw [ite_eq_left (mem_powerset.1 ht₁ hp1), Nat.cast_one]
      · have hv : (if (p ∈ t₁ ∧ p ∉ t₂) ∨ (p ∈ t₂ ∧ p ∉ t₁) then 1
            else n.factorization p + (if p ∈ t₁ then 1 else 0) + 1) = 1 :=
          ite_eq_left (Or.inr ⟨hp2, hp1⟩)
        rw [hv, ite_eq_right hp1, ite_eq_left hp2]
        simp only [hB]
        rw [ite_eq_left (mem_powerset.1 ht₂ hp2), Nat.cast_one]
      · have hv : (if (p ∈ t₁ ∧ p ∉ t₂) ∨ (p ∈ t₂ ∧ p ∉ t₁) then 1
            else n.factorization p + (if p ∈ t₁ then 1 else 0) + 1)
            = n.factorization p + 1 := by
          rw [ite_eq_right (by tauto), ite_eq_right hp1]
        rw [hv, ite_eq_right hp1, ite_eq_right hp2]
        simp only [hA]
        push_cast
        ring
    · rw [ite_eq_right hadm]
      obtain ⟨p, hpmem, hp3⟩ := Finset.not_subset.1 hadm
      refine (Finset.prod_eq_zero
        (hSsub (mem_powerset.1 ht₁ (mem_inter.1 hpmem).1)) ?_).symm
      rw [ite_eq_left (mem_inter.1 hpmem).1, ite_eq_left (mem_inter.1 hpmem).2]
      simp only [hD]
      exact ite_eq_right hp3
  have hinner : ∀ h₁ : ℕ, (∑ h₂ ∈ (powRad 2 n).divisors,
      (if h₁.primeFactors ∩ h₂.primeFactors ⊆ (powRad 3 n).primeFactors
        then (genusUnram n h₁ h₂ : ℝ) else 0))
      = ∑ t₂ ∈ (powRad 2 n).primeFactors.powerset,
        (if h₁.primeFactors ∩ (∏ p ∈ t₂, p).primeFactors ⊆ (powRad 3 n).primeFactors
          then (genusUnram n h₁ (∏ p ∈ t₂, p) : ℝ) else 0) := fun h₁ =>
    sum_divisors_eq_sum_powerset (squarefree_powRad 2 n) _
  calc ∑ q ∈ genusPairs n, (genusUnram n q.1 q.2 : ℝ)
      = ∑ h₁ ∈ (powRad 2 n).divisors, ∑ h₂ ∈ (powRad 2 n).divisors,
          (if h₁.primeFactors ∩ h₂.primeFactors ⊆ (powRad 3 n).primeFactors
            then (genusUnram n h₁ h₂ : ℝ) else 0) := by
        rw [genusPairs, Finset.sum_filter, Finset.sum_product]
    _ = ∑ t₁ ∈ (powRad 2 n).primeFactors.powerset,
          ∑ t₂ ∈ (powRad 2 n).primeFactors.powerset,
            ∏ p ∈ n.primeFactors, (if p ∈ t₁ then (if p ∈ t₂ then D p else B p)
              else (if p ∈ t₂ then B p else A p)) := by
        rw [Finset.sum_congr rfl fun h₁ (_ : h₁ ∈ (powRad 2 n).divisors) => hinner h₁,
          sum_divisors_eq_sum_powerset (squarefree_powRad 2 n)]
        exact Finset.sum_congr rfl fun t₁ ht₁ =>
          Finset.sum_congr rfl fun t₂ ht₂ => key t₁ ht₁ t₂ ht₂
    _ = ∏ p ∈ n.primeFactors, (A p + B p + B p + D p) :=
        sum_sum_powerset_prod hSsub A B B D
          (fun p _ hpS => by simp only [hB]; exact ite_eq_right hpS)
          (fun p _ hpS => by simp only [hB]; exact ite_eq_right hpS)
          (fun p _ hpS => by simp only [hD]; exact ite_eq_right fun h => hpS (h32 h))
    _ = ∏ p ∈ n.primeFactors, genusLocal (n.factorization p) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        simp only [hA, hB, hD, hS2 p hp, hS3 p hp]
        exact genusLocal_eq (n.factorization p)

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
the pair $(y_1 / \gcd(y_1, m), y_2 / \gcd(y_2, m))$, whose product is $W$. The two gcds are
counted by the divisors of any $R \ne 0$ that both of them divide. -/
lemma card_le_card_divisors_sq_mul_of_coprimePart_le {m X R : ℕ} (hR : R ≠ 0)
    {T : Finset (ℕ × ℕ)} (hT : ∀ y ∈ T, 0 < y.1 ∧ 0 < y.2 ∧ coprimePart m y ≤ X ∧
      y.1.gcd m ∣ R ∧ y.2.gcd m ∣ R) :
    #T ≤ #R.divisors ^ 2 * #{p ∈ Icc 1 X ×ˢ Icc 1 X | p.1 * p.2 ≤ X} := by
  classical
  rw [sq, ← card_product, ← card_product]
  refine card_le_card_of_injOn (fun y : ℕ × ℕ =>
    ((y.1.gcd m, y.2.gcd m), (y.1 / y.1.gcd m, y.2 / y.2.gcd m))) ?_ ?_
  · intro y hy
    obtain ⟨hy₁, hy₂, hW, hd₁, hd₂⟩ := hT y (mem_coe.1 hy)
    have hu : 0 < y.1 / y.1.gcd m :=
      Nat.div_pos (Nat.gcd_le_left _ hy₁) (Nat.gcd_pos_of_pos_left _ hy₁)
    have hv : 0 < y.2 / y.2.gcd m :=
      Nat.div_pos (Nat.gcd_le_left _ hy₂) (Nat.gcd_pos_of_pos_left _ hy₂)
    simp only [coprimePart] at hW
    simp only [coe_product, Set.mem_prod, mem_coe, Nat.mem_divisors, mem_filter, mem_product,
      mem_Icc]
    exact ⟨⟨⟨hd₁, hR⟩, hd₂, hR⟩,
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

/-- **The weighted version.** A nonnegative weight depending only on $\gcd(y_1, n)$ sums
over $T$ to at most its sum over the admissible pairs `genusPairs n`, times the number of
coprime parts. Bounding each fibre by its largest value instead would cost the weight's
maximum times the number of pairs. -/
lemma sum_le_sum_genusPairs_mul_of_coprimePart_le {n X : ℕ} {T : Finset (ℕ × ℕ)}
    {w : ℕ × ℕ → ℝ} (hw : ∀ m, 0 ≤ w m)
    (hT : ∀ y ∈ T, 0 < y.1 ∧ 0 < y.2 ∧ coprimePart n y ≤ X ∧
      (y.1.gcd n, y.2.gcd n) ∈ genusPairs n) :
    ∑ y ∈ T, w (y.1.gcd n, y.2.gcd n) ≤
      (∑ q ∈ genusPairs n, w q) * #{p ∈ Icc 1 X ×ˢ Icc 1 X | p.1 * p.2 ≤ X} := by
  classical
  have hinj : ∀ y ∈ T, ∀ z ∈ T,
      ((y.1.gcd n, y.2.gcd n), (y.1 / y.1.gcd n, y.2 / y.2.gcd n)) =
        ((z.1.gcd n, z.2.gcd n), (z.1 / z.1.gcd n, z.2 / z.2.gcd n)) → y = z := by
    intro y _ z _ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := heq
    refine Prod.ext ?_ ?_
    · calc y.1 = y.1.gcd n * (y.1 / y.1.gcd n) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_left y.1 n)).symm
        _ = z.1.gcd n * (z.1 / z.1.gcd n) := by rw [h₃, h₁]
        _ = z.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left z.1 n)
    · calc y.2 = y.2.gcd n * (y.2 / y.2.gcd n) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_left y.2 n)).symm
        _ = z.2.gcd n * (z.2 / z.2.gcd n) := by rw [h₄, h₂]
        _ = z.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left z.2 n)
  have hsub : (T.image fun y : ℕ × ℕ =>
        ((y.1.gcd n, y.2.gcd n), (y.1 / y.1.gcd n, y.2 / y.2.gcd n))) ⊆
      genusPairs n ×ˢ {p ∈ Icc 1 X ×ˢ Icc 1 X | p.1 * p.2 ≤ X} := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    obtain ⟨hy₁, hy₂, hW, hq⟩ := hT y hy
    have hu : 0 < y.1 / y.1.gcd n :=
      Nat.div_pos (Nat.gcd_le_left _ hy₁) (Nat.gcd_pos_of_pos_left _ hy₁)
    have hv : 0 < y.2 / y.2.gcd n :=
      Nat.div_pos (Nat.gcd_le_left _ hy₂) (Nat.gcd_pos_of_pos_left _ hy₂)
    simp only [coprimePart] at hW
    exact mem_product.2 ⟨hq, mem_filter.2 ⟨mem_product.2
      ⟨mem_Icc.2 ⟨hu, (Nat.le_mul_of_pos_right _ hv).trans hW⟩,
        mem_Icc.2 ⟨hv, (Nat.le_mul_of_pos_left _ hu).trans hW⟩⟩, hW⟩⟩
  calc ∑ y ∈ T, w (y.1.gcd n, y.2.gcd n)
      = ∑ z ∈ T.image (fun y : ℕ × ℕ =>
          ((y.1.gcd n, y.2.gcd n), (y.1 / y.1.gcd n, y.2 / y.2.gcd n))), w z.1 := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ z ∈ genusPairs n ×ˢ {p ∈ Icc 1 X ×ˢ Icc 1 X | p.1 * p.2 ≤ X}, w z.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hw _
    _ = (∑ q ∈ genusPairs n, w q) * #{p ∈ Icc 1 X ×ˢ Icc 1 X | p.1 * p.2 ≤ X} := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.mul_sum]
        ring

/-- The primitive pairs of $m$ with $W \le X$. -/
lemma card_filter_coprimePart_le (m X : ℕ) :
    #{y ∈ primitiveActivePairs m | coprimePart m y ≤ X} ≤
      #m.divisors ^ 2 * #{p ∈ Icc 1 X ×ˢ Icc 1 X | p.1 * p.2 ≤ X} := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [primitiveActivePairs, activePairs, cubePairs]
  refine card_le_card_divisors_sq_mul_of_coprimePart_le (m := m) (R := m) hm.ne'
    fun y hy => ?_
  obtain ⟨hy, hW⟩ := mem_filter.1 hy
  obtain ⟨hs₁, hs₂, -⟩ := mem_primitiveActivePairs.1 hy
  exact ⟨Nat.pos_of_ne_zero hs₁.ne_zero, Nat.pos_of_ne_zero hs₂.ne_zero, hW,
    Nat.gcd_dvd_right _ _, Nat.gcd_dvd_right _ _⟩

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

/-- The map $(x_1, x_2) \mapsto (y_1^2 x_1 / H) + (y_2 x_2 / H) \sqrt{-y_1 y_2}$ sends
solutions of $y_1^3 x_1^2 + y_2^3 x_2^2 = n$ injectively to elements of norm $M$ in
$\mathbb{Z}[\sqrt{-y_1 y_2}]$, where $H^2 M = y_1 n$. Counting those elements with
`ncard_norm_eq_le_prod` skips the primes of $T$, which ramify. With $H = 1$ and
$T = \emptyset$ this is the plain count $6 d(y_1 n)$; the sublattice $H \mid y_1^2 x_1$ and
$H \mid y_2 x_2$ and the ramified primes are what lower the weight. -/
lemma card_quadReps_cube_le_of_dvd {y₁ y₂ n H M : ℕ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hn : 0 < n) (hH : 0 < H) (hM : y₁ * n = H ^ 2 * M)
    (hd₁ : ∀ x ∈ quadReps (y₁ ^ 3) (y₂ ^ 3) n, H ∣ y₁ ^ 2 * x.1)
    (hd₂ : ∀ x ∈ quadReps (y₁ ^ 3) (y₂ ^ 3) n, H ∣ y₂ * x.2) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ p ∣ y₁ * y₂ ∧ ¬ p ^ 2 ∣ y₁ * y₂) :
    #(quadReps (y₁ ^ 3) (y₂ ^ 3) n) ≤
      6 * ∏ p ∈ M.primeFactors \ T, (M.factorization p + 1) := by
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with rfl | h
    · rw [mul_zero] at hM
      exact absurd hM (Nat.mul_pos hy₁ hn).ne'
    · exact h
  refine le_trans ?_ (ncard_norm_eq_le_prod (y₁ * y₂) M (Nat.mul_pos hy₁ hy₂) hM0 T hT)
  rw [← Set.ncard_coe_finset (quadReps (y₁ ^ 3) (y₂ ^ 3) n)]
  refine Set.ncard_le_ncard_of_injOn
    (fun x : ℕ × ℕ =>
      (⟨((y₁ ^ 2 * x.1 / H : ℕ) : ℤ), ((y₂ * x.2 / H : ℕ) : ℤ)⟩ :
        ℤ√(-((y₁ * y₂ : ℕ) : ℤ)))) ?_ ?_
    (finite_setOf_norm_eq (y₁ * y₂) (Nat.mul_pos hy₁ hy₂) _)
  · rintro ⟨x₁, x₂⟩ hx
    have hxm : (x₁, x₂) ∈ quadReps (y₁ ^ 3) (y₂ ^ 3) n := mem_coe.1 hx
    have ha : H * (y₁ ^ 2 * x₁ / H) = y₁ ^ 2 * x₁ := Nat.mul_div_cancel' (hd₁ _ hxm)
    have hb : H * (y₂ * x₂ / H) = y₂ * x₂ := Nat.mul_div_cancel' (hd₂ _ hxm)
    have heq : y₁ ^ 3 * x₁ ^ 2 + y₂ ^ 3 * x₂ ^ 2 = n := (mem_filter.1 hxm).2
    have hkey : y₁ ^ 2 * x₁ / H * (y₁ ^ 2 * x₁ / H)
        + y₁ * y₂ * (y₂ * x₂ / H * (y₂ * x₂ / H)) = M := by
      refine Nat.eq_of_mul_eq_mul_left (pow_pos hH 2) ?_
      calc H ^ 2 * (y₁ ^ 2 * x₁ / H * (y₁ ^ 2 * x₁ / H)
              + y₁ * y₂ * (y₂ * x₂ / H * (y₂ * x₂ / H)))
          = H * (y₁ ^ 2 * x₁ / H) * (H * (y₁ ^ 2 * x₁ / H))
            + y₁ * y₂ * (H * (y₂ * x₂ / H) * (H * (y₂ * x₂ / H))) := by ring
        _ = y₁ ^ 2 * x₁ * (y₁ ^ 2 * x₁) + y₁ * y₂ * (y₂ * x₂ * (y₂ * x₂)) := by rw [ha, hb]
        _ = y₁ * (y₁ ^ 3 * x₁ ^ 2 + y₂ ^ 3 * x₂ ^ 2) := by ring
        _ = H ^ 2 * M := by rw [heq]; exact hM
    simp only [Set.mem_ofPred_eq, Zsqrtd.norm_def, ← hkey]
    push_cast
    ring
  · rintro ⟨x₁, x₂⟩ hx ⟨x₁', x₂'⟩ hx' h
    have hxm : (x₁, x₂) ∈ quadReps (y₁ ^ 3) (y₂ ^ 3) n := mem_coe.1 hx
    have hxm' : (x₁', x₂') ∈ quadReps (y₁ ^ 3) (y₂ ^ 3) n := mem_coe.1 hx'
    simp only [Zsqrtd.ext_iff] at h
    have h₁ : y₁ ^ 2 * x₁ = y₁ ^ 2 * x₁' := by
      rw [← Nat.mul_div_cancel' (hd₁ _ hxm), ← Nat.mul_div_cancel' (hd₁ _ hxm')]
      exact congrArg (H * ·) (by exact_mod_cast h.1)
    have h₂ : y₂ * x₂ = y₂ * x₂' := by
      rw [← Nat.mul_div_cancel' (hd₂ _ hxm), ← Nat.mul_div_cancel' (hd₂ _ hxm')]
      exact congrArg (H * ·) (by exact_mod_cast h.2)
    rw [Nat.eq_of_mul_eq_mul_left (by positivity) h₁, Nat.eq_of_mul_eq_mul_left hy₂ h₂]

/-- Splitting off a coprime factor `u` costs a factor `d(u)`. -/
lemma prod_sdiff_le_mul_card_divisors {M M' u : ℕ} (hM' : M' ≠ 0) (hu : u ≠ 0)
    (hcop : Nat.Coprime M' u) (hsplit : M = M' * u) (T : Finset ℕ) :
    ∏ p ∈ M.primeFactors \ T, (M.factorization p + 1)
      ≤ (∏ p ∈ M'.primeFactors \ T, (M'.factorization p + 1)) * #u.divisors := by
  rw [hsplit, prod_sdiff_factorization_mul hM' hu hcop]
  exact Nat.mul_le_mul_left _ (prod_sdiff_le_card_divisors hu T)

/-- For a pair with $W \le X$, the number of solutions $(x_1, x_2)$ is at most
$6 D \cdot$ `genusUnram n g₁ g₂`, with $g_i = \gcd(y_i, n)$ and $D$ bounding $d(u)$ for
$u \le X$. Here $y_1 = g_1 u$ with $u \le W$ coprime to $n$, and $y_1 n / H^2 = M' u$ for
$H$ the conductor and $M'$ the rescaled modulus, so the coprime part $u$ costs a factor
$d(u)$ and the rest is the unramified divisor count of $M'$. -/
lemma card_quadReps_cube_le_of_coprimePart_le {n X : ℕ} (hn : 0 < n) {y : ℕ × ℕ}
    (hs₁ : Squarefree y.1) (hs₂ : Squarefree y.2) (hW : coprimePart n y ≤ X) {D : ℝ}
    (hD : ∀ u ∈ Icc 1 X, (#u.divisors : ℝ) ≤ D) :
    (#(quadReps (y.1 ^ 3) (y.2 ^ 3) n) : ℝ) ≤
      6 * D * (genusUnram n (y.1.gcd n) (y.2.gcd n) : ℝ) := by
  classical
  have hy₁ : 0 < y.1 := Nat.pos_of_ne_zero hs₁.ne_zero
  have hy₂ : 0 < y.2 := Nat.pos_of_ne_zero hs₂.ne_zero
  have hu : 0 < y.1 / y.1.gcd n :=
    Nat.div_pos (Nat.gcd_le_left _ hy₁) (Nat.gcd_pos_of_pos_left _ hy₁)
  have hv : 0 < y.2 / y.2.gcd n :=
    Nat.div_pos (Nat.gcd_le_left _ hy₂) (Nat.gcd_pos_of_pos_left _ hy₂)
  have huX : y.1 / y.1.gcd n ∈ Icc 1 X :=
    mem_Icc.2 ⟨hu, (Nat.le_mul_of_pos_right _ hv).trans hW⟩
  have hD0 : (0 : ℝ) ≤ D := le_trans (Nat.cast_nonneg _) (hD _ huX)
  rcases Finset.eq_empty_or_nonempty (quadReps (y.1 ^ 3) (y.2 ^ 3) n) with hemp | ⟨x₀, hx₀⟩
  · rw [hemp, card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hD0) (Nat.cast_nonneg _)
  have heq₀ : x₀.1 ^ 2 * y.1 ^ 3 + x₀.2 ^ 2 * y.2 ^ 3 = n := by
    have := (mem_filter.1 hx₀).2
    rw [← this]
    ring
  have hg₁ : y.1.gcd n ∣ powRad 2 n := gcd_dvd_powRad_two hn.ne' hs₁ heq₀
  have hg₂ : y.2.gcd n ∣ powRad 2 n :=
    gcd_dvd_powRad_two hn.ne' hs₂ (by rw [add_comm]; exact heq₀)
  have hH : 0 < genusRad (y.1.gcd n) (y.2.gcd n) :=
    Nat.pos_of_ne_zero (genusRad_ne_zero _ _)
  have hdvd : genusRad (y.1.gcd n) (y.2.gcd n) ^ 2 ∣ y.1 * n :=
    (sq_genusRad_dvd hn.ne' hg₁ hg₂).trans
      (Nat.mul_dvd_mul_right (Nat.gcd_dvd_left y.1 n) n)
  have hM : y.1 * n = genusRad (y.1.gcd n) (y.2.gcd n) ^ 2 *
      (y.1 * n / genusRad (y.1.gcd n) (y.2.gcd n) ^ 2) := (Nat.mul_div_cancel' hdvd).symm
  have hsol : ∀ x ∈ quadReps (y.1 ^ 3) (y.2 ^ 3) n,
      x.1 ^ 2 * y.1 ^ 3 + x.2 ^ 2 * y.2 ^ 3 = n ∧ x.1 ≠ 0 ∧ x.2 ≠ 0 := by
    intro x hx
    obtain ⟨hmem, hx'⟩ := mem_filter.1 hx
    obtain ⟨h₁, h₂⟩ := mem_product.1 hmem
    exact ⟨by rw [← hx']; ring, Nat.one_le_iff_ne_zero.1 (mem_Icc.1 h₁).1,
      Nat.one_le_iff_ne_zero.1 (mem_Icc.1 h₂).1⟩
  have hcard := card_quadReps_cube_le_of_dvd hy₁ hy₂ hn hH hM
    (fun x hx => genusRad_dvd_sq_mul (hsol x hx).2.1 hn.ne' hs₁ (hsol x hx).1)
    (fun x hx => genusRad_dvd_mul (hsol x hx).2.2 hn.ne' hs₂ (hsol x hx).1)
    (genusRad (y.1.gcd n) (y.2.gcd n)).primeFactors
    fun p hp => prime_dvd_mul_of_mem_primeFactors_genusRad hs₁ hs₂ hp
  have hsplit : y.1 * n / genusRad (y.1.gcd n) (y.2.gcd n) ^ 2
      = genusMod n (y.1.gcd n) (y.2.gcd n) * (y.1 / y.1.gcd n) := by
    refine Nat.eq_of_mul_eq_mul_left (pow_pos hH 2) ?_
    rw [← hM, ← mul_assoc, mul_genusMod hn.ne' hg₁ hg₂, mul_right_comm,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left y.1 n)]
  have hun : Nat.Coprime (y.1 / y.1.gcd n) n := by
    by_contra hc
    obtain ⟨p, hpp, hpu, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
    have hpa : p ∣ y.1.gcd n :=
      Nat.dvd_gcd (hpu.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))) hpn
    have hsq : p * p ∣ y.1 := by
      conv_rhs => rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left y.1 n)]
      exact mul_dvd_mul hpu hpa
    exact hpp.one_lt.ne' (Nat.isUnit_iff.1 (hs₁ p hsq))
  have hM'0 : genusMod n (y.1.gcd n) (y.2.gcd n) ≠ 0 := by
    rintro h0
    have h := mul_genusMod hn.ne' hg₁ hg₂
    rw [h0, mul_zero] at h
    exact mul_ne_zero (Nat.gcd_pos_of_pos_left _ hy₁).ne' hn.ne' h.symm
  have hcop : Nat.Coprime (genusMod n (y.1.gcd n) (y.2.gcd n)) (y.1 / y.1.gcd n) :=
    (Nat.Coprime.coprime_dvd_right
      ⟨genusRad (y.1.gcd n) (y.2.gcd n) ^ 2, by rw [← mul_genusMod hn.ne' hg₁ hg₂]; ring⟩
      ((Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right y.1 n) hun).mul_right hun)).symm
  have hbound := prod_sdiff_le_mul_card_divisors hM'0 hu.ne' hcop hsplit
    (genusRad (y.1.gcd n) (y.2.gcd n)).primeFactors
  rw [prod_genusMod_eq_genusUnram hn.ne' hg₁ hg₂] at hbound
  have final : ∀ Q G du : ℕ, #(quadReps (y.1 ^ 3) (y.2 ^ 3) n) ≤ 6 * Q → Q ≤ G * du →
      (du : ℝ) ≤ D → (#(quadReps (y.1 ^ 3) (y.2 ^ 3) n) : ℝ) ≤ 6 * D * G := by
    intro Q G du h1 h2 h3
    have h1' : (#(quadReps (y.1 ^ 3) (y.2 ^ 3) n) : ℝ) ≤ 6 * (Q : ℝ) := by exact_mod_cast h1
    have h2' : (Q : ℝ) ≤ (G : ℝ) * (du : ℝ) := by exact_mod_cast h2
    nlinarith [Nat.cast_nonneg (α := ℝ) G, Nat.cast_nonneg (α := ℝ) du]
  exact final _ _ _ hcard hbound (hD _ huX)

/-- Under the hypotheses of the counting step,
$\# \{(x_1, y_1, x_2, y_2)\} \le b + 6 D \left(\sum_{(h_1, h_2)}
\text{`genusUnram`}\right) X (1 + \log X)$, where the sum is over `genusPairs n` and $D$
bounds $d(u)$ for $u \le X$. A solution contributes the pair
$(\gcd(y_1, n), \gcd(y_2, n))$ (`mem_genusPairs_of_eq`), and its fibre has at most
$6 D$ `genusUnram` elements. The local factor at a prime with $n$-exponent $e$ is
$(e+1)^2 (2e+1)$ for the cruder count $d(n)^2 d(n^2)$, and only $5$ here when $e = 2$. -/
theorem card_paramReps_le_of_vojta {k : ℕ} {η C : ℝ} (hη : 0 ≤ η)
    {P : MvPolynomial (Fin k) ℚ} (hP : P ≠ 0)
    (hV : ∀ t : Fin k → ℚ, (∀ j, 0 < t j ∧ t j < 1) → MvPolynomial.eval t P ≠ 0 →
      (1 - η) * ∑ j, Real.log (t j).den ≤ Real.log (contactRad t) + C)
    {b : ℕ} (hb : ∀ j, P.degreeOf j ≤ b) {n X : ℕ} (hX : 0 < X)
    (hlog : (1 + η * k) * Real.log n + C < k / 2 * Real.log X) {D : ℝ}
    (hD : ∀ u ∈ Icc 1 X, (#u.divisors : ℝ) ≤ D) :
    (#(paramReps n) : ℝ) ≤
      b + 6 * D * (∑ q ∈ genusPairs n, (genusUnram n q.1 q.2 : ℝ)) *
        (X * (1 + Real.log X)) := by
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
      (#{p ∈ S | (p.1.2, p.2.2) = y} : ℝ) ≤
        6 * D * (genusUnram n (y.1.gcd n) (y.2.gcd n) : ℝ) := by
    intro y hy
    obtain ⟨p₀, hp₀, rfl⟩ := mem_image.1 hy
    obtain ⟨hp₀', hW⟩ := mem_filter.1 hp₀
    obtain ⟨-, -, hs₁, hs₂, heq⟩ := mem_paramReps.1 hp₀'
    have hy₁ : 0 < p₀.1.2 := Nat.pos_of_ne_zero hs₁.ne_zero
    have hy₂ : 0 < p₀.2.2 := Nat.pos_of_ne_zero hs₂.ne_zero
    refine le_trans ?_ (card_quadReps_cube_le_of_coprimePart_le hn
      (y := (p₀.1.2, p₀.2.2)) hs₁ hs₂ hW hD)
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
  have hpairs : ∀ y ∈ S.image (fun p : (ℕ × ℕ) × ℕ × ℕ => (p.1.2, p.2.2)),
      0 < y.1 ∧ 0 < y.2 ∧ coprimePart n y ≤ X ∧
        (y.1.gcd n, y.2.gcd n) ∈ genusPairs n := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    obtain ⟨hp', hW⟩ := mem_filter.1 hp
    obtain ⟨-, -, hs₁, hs₂, heq⟩ := mem_paramReps.1 hp'
    exact ⟨Nat.pos_of_ne_zero hs₁.ne_zero, Nat.pos_of_ne_zero hs₂.ne_zero, hW,
      mem_genusPairs_of_eq hn.ne' hs₁ hs₂ heq⟩
  have hsum : ∑ y ∈ S.image (fun p : (ℕ × ℕ) × ℕ × ℕ => (p.1.2, p.2.2)),
      (genusUnram n (y.1.gcd n) (y.2.gcd n) : ℝ) ≤
      (∑ q ∈ genusPairs n, (genusUnram n q.1 q.2 : ℝ)) *
        #{p ∈ Icc 1 X ×ˢ Icc 1 X | p.1 * p.2 ≤ X} :=
    sum_le_sum_genusPairs_mul_of_coprimePart_le (n := n) (X := X)
      (T := S.image fun p : (ℕ × ℕ) × ℕ × ℕ => (p.1.2, p.2.2))
      (w := fun q => (genusUnram n q.1 q.2 : ℝ)) (fun _ => Nat.cast_nonneg _) hpairs
  have hG0 : (0 : ℝ) ≤ ∑ q ∈ genusPairs n, (genusUnram n q.1 q.2 : ℝ) :=
    Finset.sum_nonneg fun _q _ => Nat.cast_nonneg _
  have h6D : (0 : ℝ) ≤ 6 * D := by linarith
  have hS' : (#S : ℝ) ≤
      6 * D * (∑ q ∈ genusPairs n, (genusUnram n q.1 q.2 : ℝ)) *
      (X * (1 + Real.log X)) := by
    calc (#S : ℝ) = ∑ y ∈ S.image (fun p : (ℕ × ℕ) × ℕ × ℕ => (p.1.2, p.2.2)),
          (#{p ∈ S | (p.1.2, p.2.2) = y} : ℝ) := by
          rw [card_eq_sum_card_image (fun p : (ℕ × ℕ) × ℕ × ℕ => (p.1.2, p.2.2)) S]
          push_cast
          rfl
      _ ≤ ∑ y ∈ S.image (fun p : (ℕ × ℕ) × ℕ × ℕ => (p.1.2, p.2.2)),
          6 * D * (genusUnram n (y.1.gcd n) (y.2.gcd n) : ℝ) := sum_le_sum hfib
      _ = 6 * D * ∑ y ∈ S.image (fun p : (ℕ × ℕ) × ℕ × ℕ => (p.1.2, p.2.2)),
          (genusUnram n (y.1.gcd n) (y.2.gcd n) : ℝ) := by rw [Finset.mul_sum]
      _ ≤ 6 * D * ((∑ q ∈ genusPairs n, (genusUnram n q.1 q.2 : ℝ)) *
          #{p ∈ Icc 1 X ×ˢ Icc 1 X | p.1 * p.2 ≤ X}) :=
          mul_le_mul_of_nonneg_left hsum h6D
      _ ≤ 6 * D * ((∑ q ∈ genusPairs n, (genusUnram n q.1 q.2 : ℝ)) *
          (X * (1 + Real.log X))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (card_filter_mul_le X) hG0) h6D
      _ = 6 * D * (∑ q ∈ genusPairs n, (genusUnram n q.1 q.2 : ℝ)) *
          (X * (1 + Real.log X)) := by ring
  rw [hsplit]
  linarith

/-- The explicit bound for $r(n)$ from the truncated inequality with $k = 8 \ell$ and
$\eta = 1 / (4 \ell)$: if $C(\ell) < \log n$ and $X = \lceil n^{1/\ell} \rceil$, then
$r(n) \le 2 + b(\ell) + 6 D \left(\sum_{(h_1, h_2)} \text{`genusUnram`}\right)
X (1 + \log X)$, where
the sum is over `genusPairs n` and $M'$ is the rescaled modulus `genusMod`. -/
theorem sumRep_le_of_truncatedVojtaWith {C : ℕ → ℝ} {b : ℕ → ℕ} (h : TruncatedVojtaWith C b)
    {ℓ n : ℕ} (hℓ : 0 < ℓ) (hn : 0 < n) (hC : C ℓ < Real.log n) {D : ℝ}
    (hD : ∀ u ∈ Icc 1 ⌈(n : ℝ) ^ (1 / (ℓ : ℝ))⌉₊, (#u.divisors : ℝ) ≤ D) :
    (sumRep {n | Powerful n} n : ℝ) ≤ 2 + b ℓ +
      6 * D * (∑ q ∈ genusPairs n, (genusUnram n q.1 q.2 : ℝ)) *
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

/-! ### The maximal order of the pair sum -/

lemma one_lt_sqrt_five : (1 : ℝ) < Real.sqrt 5 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]

/-- **The explicit bound for the weighted pair sum.** The local factor is `genusLocal`,
with $L(e) \le \sqrt{5}^{\,e}$ and $L(e) \le 1 + 4 e$, so
`prod_factorization_le_rpow_mul_pow` applies with $K = \sqrt{5}$ and $c = 4$. -/
lemma sum_genusPairs_le_rpow_mul_pow {n : ℕ} (hn : n ≠ 0) {s : ℝ} (hs : 0 < s) :
    ∑ q ∈ genusPairs n, (genusUnram n q.1 q.2 : ℝ) ≤
      (n : ℝ) ^ s * (1 + 8 * Real.log n) ^ ⌈Real.sqrt 5 ^ (1 / s)⌉₊ := by
  have h := prod_factorization_le_rpow_mul_pow (g := genusLocal) (K := Real.sqrt 5) (c := 4)
    hn hs one_lt_sqrt_five.le (by norm_num) one_le_genusLocal genusLocal_le_pow
    genusLocal_le_linear
  have e2 : (1 : ℝ) + 2 * 4 * Real.log n = 1 + 8 * Real.log n := by ring
  rw [sum_genusPairs_eq_prod n, ← e2]
  exact h

/-- **The maximal order of the weighted pair sum.** For every $\delta > 0$ and all large
$n$, $\sum_{(h_1, h_2)} \text{`genusUnram`}
\le n^{(\tfrac12 \log 5 + \delta) / \log \log n}$. The constant is $\log L(2) / 2$ for
$L(2) = 5$, the local factor at a prime with $n$-exponent $2$. It replaces the
$\tfrac12 \log 6$ of the sum that keeps the ramified primes, the $\tfrac12 \log 10$ of
the sum without the sublattice, the $\log 4$ of the count $d(R)^2 d(Rn)$, and the
$\log 12$ that $d(n)^2 d(n^2)$ gives. -/
theorem sum_genusPairs_le_rpow_div_log_log {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∑ q ∈ genusPairs n, (genusUnram n q.1 q.2 : ℝ) ≤
      (n : ℝ) ^ ((Real.log 5 / 2 + δ) / Real.log (Real.log n)) := by
  rw [← Real.log_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  exact le_rpow_div_log_log_of_le_rpow_mul_pow (K := Real.sqrt 5) (M := 8) one_lt_sqrt_five
    (by norm_num) (fun n hn s hs => sum_genusPairs_le_rpow_mul_pow hn hs) hδ

/-! ### The rate -/

/-- **The maximal order from the truncated Vojta inequality with a rate.** Assume the
truncated inequality for $k = 8 \ell$ and $\eta = 1 / (4 \ell)$ with constant $C(\ell)$ and
exceptional degree $b(\ell)$, where $C(\ell) \le e^{A \ell}$ and
$\log b(\ell) \le e^{A \ell}$ for all large $\ell$. Then for every $\delta > 0$ and all
large $n$,
$$r(n) \le n^{(A + \tfrac12 \log 5 + \delta) / \log \log n}.$$
The proof takes $\ell = \lceil \log \log n / (A + \delta / 5) \rceil$. The constant
$\tfrac12 \log 5$ is the maximal order of $\sum_{(h_1, h_2)} \text{`genusUnram`}$ over
`genusPairs n`.
It is $1.29$ times the constant $\log 2$ of the unconditional lower bound of Step 14. -/
theorem sumRep_le_rpow_div_log_log_of_truncatedVojtaWith {C : ℕ → ℝ} {b : ℕ → ℕ} {A : ℝ}
    (hA : 0 < A) (h : TruncatedVojtaWith C b)
    (hC : ∀ᶠ ℓ : ℕ in atTop, C ℓ ≤ Real.exp (A * ℓ))
    (hb : ∀ᶠ ℓ : ℕ in atTop, Real.log (b ℓ) ≤ Real.exp (A * ℓ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (sumRep {n | Powerful n} n : ℝ) ≤
      (n : ℝ) ^ ((A + Real.log 5 / 2 + δ) / Real.log (Real.log n)) := by
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 (hC.and hb)
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl4 : (1 : ℝ) / 2 ≤ Real.log 5 / 2 := by
    have h₂ := Real.log_le_log (show (0 : ℝ) < 4 by norm_num) (show (4 : ℝ) ≤ 5 by norm_num)
    have h₄ : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    linarith [Real.log_two_gt_d9]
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
    sum_genusPairs_le_rpow_div_log_log (show 0 < δ / 20 by positivity),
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
      (sumRep {n | Powerful n} n : ℝ) ≤ 2 + b ℓ +
        6 * D * (∑ q ∈ genusPairs n, (genusUnram n q.1 q.2 : ℝ)) *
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
  -- the maximal order of the weighted pair sum
  have hτ : ∑ q ∈ genusPairs n, (genusUnram n q.1 q.2 : ℝ) ≤
      Real.exp ((Real.log 5 / 2 + δ / 5) * (L / z)) := by
    rw [hpow] at hW
    refine hW.trans (Real.exp_le_exp.2 ?_)
    have e : (Real.log 5 / 2 + δ / 20) / z * L = (Real.log 5 / 2 + δ / 20) * (L / z) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith only [hδ]) hy0.le
  have hmain' := hmain (C₁ * (X : ℝ) ^ δ₃) hD
  -- the main term
  have hlogX0 : 0 ≤ 1 + Real.log X := by
    have := Real.log_nonneg hX1
    linarith
  have hterm : 6 * (C₁ * (X : ℝ) ^ δ₃) * (∑ q ∈ genusPairs n, (genusUnram n q.1 q.2 : ℝ)) * (X * (1 + Real.log X)) ≤
      12 * C₁ * (2 : ℝ) ^ δ₃ * Real.exp ((A + Real.log 5 / 2 + 4 * δ / 5) * (L / z)) := by
    have e : (A + Real.log 5 / 2 + 4 * δ / 5) * (L / z) =
        δ / 5 * (L / z) + (Real.log 5 / 2 + δ / 5) * (L / z) +
          ((A + δ₁) * (L / z) + δ / 5 * (L / z)) := by
      rw [hδ₁]
      ring
    calc 6 * (C₁ * (X : ℝ) ^ δ₃) * (∑ q ∈ genusPairs n, (genusUnram n q.1 q.2 : ℝ)) * (X * (1 + Real.log X))
        ≤ 6 * (C₁ * (2 : ℝ) ^ δ₃ * Real.exp (δ / 5 * (L / z))) *
            Real.exp ((Real.log 5 / 2 + δ / 5) * (L / z)) *
            (2 * Real.exp ((A + δ₁) * (L / z)) * Real.exp (δ / 5 * (L / z))) := by
          gcongr
      _ = 12 * C₁ * (2 : ℝ) ^ δ₃ *
            Real.exp ((A + Real.log 5 / 2 + 4 * δ / 5) * (L / z)) := by
          rw [e, Real.exp_add, Real.exp_add, Real.exp_add]
          ring
  -- absorb the constants
  have hE1 : (1 : ℝ) ≤ Real.exp ((A + Real.log 5 / 2 + 4 * δ / 5) * (L / z)) :=
    Real.one_le_exp (by positivity)
  have hE2 : Real.exp (L / z / 2) ≤
      Real.exp ((A + Real.log 5 / 2 + 4 * δ / 5) * (L / z)) := by
    refine Real.exp_le_exp.2 ?_
    have : (1 : ℝ) / 2 * (L / z) ≤ (A + Real.log 5 / 2 + 4 * δ / 5) * (L / z) :=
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
      ≤ 2 + b ℓ + 6 * (C₁ * (X : ℝ) ^ δ₃) *
          (∑ q ∈ genusPairs n, (genusUnram n q.1 q.2 : ℝ)) *
          (X * (1 + Real.log X)) := hmain'
    _ ≤ M * Real.exp ((A + Real.log 5 / 2 + 4 * δ / 5) * (L / z)) := by
        have e : M * Real.exp ((A + Real.log 5 / 2 + 4 * δ / 5) * (L / z)) =
            3 * Real.exp ((A + Real.log 5 / 2 + 4 * δ / 5) * (L / z)) +
              12 * C₁ * (2 : ℝ) ^ δ₃ *
                Real.exp ((A + Real.log 5 / 2 + 4 * δ / 5) * (L / z)) := by
          rw [hM]
          ring
        rw [e]
        linarith
    _ ≤ Real.exp (δ / 5 * (L / z)) *
          Real.exp ((A + Real.log 5 / 2 + 4 * δ / 5) * (L / z)) :=
        mul_le_mul_of_nonneg_right hMexp (Real.exp_pos _).le
    _ = (n : ℝ) ^ ((A + Real.log 5 / 2 + δ) / z) := by
        rw [hpow, ← Real.exp_add]
        congr 1
        ring

/-- The same bound with the constant $2 A + \tfrac12 \log 5$. -/
theorem sumRep_le_rpow_two_mul_div_log_log_of_truncatedVojtaWith {C : ℕ → ℝ} {b : ℕ → ℕ}
    {A : ℝ} (hA : 0 < A) (h : TruncatedVojtaWith C b)
    (hC : ∀ᶠ ℓ : ℕ in atTop, C ℓ ≤ Real.exp (A * ℓ))
    (hb : ∀ᶠ ℓ : ℕ in atTop, Real.log (b ℓ) ≤ Real.exp (A * ℓ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (sumRep {n | Powerful n} n : ℝ) ≤
      (n : ℝ) ^ ((2 * A + Real.log 5 / 2 + δ) / Real.log (Real.log n)) := by
  filter_upwards [sumRep_le_rpow_div_log_log_of_truncatedVojtaWith hA h hC hb hδ,
    tendsto_log_log_natCast_atTop.eventually_ge_atTop 1] with n hn hz1
  obtain ⟨-, -, hn0⟩ := exp_log_log_eq hz1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.cast_pos.1 hn0
  refine hn.trans (Real.rpow_le_rpow_of_exponent_le hn1 ?_)
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- **The maximal order, in the $o(1)$ form.** Under the hypotheses of
`sumRep_le_rpow_div_log_log_of_truncatedVojtaWith`,
$r(n) \le n^{(A + \tfrac12 \log 5 + o(1)) / \log \log n}$. -/
theorem exists_isLittleO_sumRep_le_of_truncatedVojtaWith {C : ℕ → ℝ} {b : ℕ → ℕ} {A : ℝ}
    (hA : 0 < A) (h : TruncatedVojtaWith C b)
    (hC : ∀ᶠ ℓ : ℕ in atTop, C ℓ ≤ Real.exp (A * ℓ))
    (hb : ∀ᶠ ℓ : ℕ in atTop, Real.log (b ℓ) ≤ Real.exp (A * ℓ)) :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop,
      (sumRep {n | Powerful n} n : ℝ) ≤
        (n : ℝ) ^ ((A + Real.log 5 / 2 + o n) / Real.log (Real.log n)) :=
  exists_isLittleO_of_eventually_le_rpow_div_log_log (sumRep {n | Powerful n})
    (by have := Real.log_pos one_lt_two; positivity)
    fun _ hδ => sumRep_le_rpow_div_log_log_of_truncatedVojtaWith hA h hC hb hδ

/-- The $o(1)$ form with the constant $2 A + \tfrac12 \log 5$:
$r(n) \le n^{(2 A + \tfrac12 \log 5 + o(1)) / \log \log n}$. -/
theorem exists_isLittleO_sumRep_le_two_mul_of_truncatedVojtaWith {C : ℕ → ℝ} {b : ℕ → ℕ}
    {A : ℝ} (hA : 0 < A) (h : TruncatedVojtaWith C b)
    (hC : ∀ᶠ ℓ : ℕ in atTop, C ℓ ≤ Real.exp (A * ℓ))
    (hb : ∀ᶠ ℓ : ℕ in atTop, Real.log (b ℓ) ≤ Real.exp (A * ℓ)) :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop,
      (sumRep {n | Powerful n} n : ℝ) ≤
        (n : ℝ) ^ ((2 * A + Real.log 5 / 2 + o n) / Real.log (Real.log n)) :=
  exists_isLittleO_of_eventually_le_rpow_div_log_log (sumRep {n | Powerful n})
    (by have := Real.log_pos one_lt_two; positivity)
    fun _ hδ => sumRep_le_rpow_two_mul_div_log_log_of_truncatedVojtaWith hA h hC hb hδ

/-! ### The rate with a subexponential constant -/

/-- A polynomial bound is subexponential. If $f(\ell) \le c \ell^d$ for all large $\ell$
then $f$ is subexponential, by $e^x \ge x^{d+1} / (d+1)!$. -/
lemma isSubexponential_of_eventually_le_mul_pow {f : ℕ → ℝ} {c : ℝ} {d : ℕ}
    (hf : ∀ᶠ ℓ : ℕ in atTop, f ℓ ≤ c * (ℓ : ℝ) ^ d) : IsSubexponential f := by
  intro A hA
  have hfac : (0 : ℝ) < (Nat.factorial (d + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (d + 1)
  have hApow : (0 : ℝ) < A ^ (d + 1) := by positivity
  filter_upwards [hf, eventually_ge_atTop
    (⌈max c 0 * Nat.factorial (d + 1) / A ^ (d + 1)⌉₊ + 1)] with ℓ hfl hℓ
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hBl : max c 0 * Nat.factorial (d + 1) / A ^ (d + 1) ≤ ℓ :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hℓ)
  have hlin : max c 0 * Nat.factorial (d + 1) ≤ A ^ (d + 1) * ℓ := by
    rw [div_le_iff₀ hApow] at hBl
    linarith [hBl]
  have hmul : max c 0 * (ℓ : ℝ) ^ d * Nat.factorial (d + 1) ≤ A ^ (d + 1) * (ℓ : ℝ) ^ (d + 1) := by
    have := mul_le_mul_of_nonneg_right hlin (pow_nonneg hℓ0 d)
    calc max c 0 * (ℓ : ℝ) ^ d * Nat.factorial (d + 1)
        = max c 0 * Nat.factorial (d + 1) * (ℓ : ℝ) ^ d := by ring
      _ ≤ A ^ (d + 1) * (ℓ : ℝ) * (ℓ : ℝ) ^ d := this
      _ = A ^ (d + 1) * (ℓ : ℝ) ^ (d + 1) := by ring
  have hx : (0 : ℝ) ≤ A * ℓ := by positivity
  refine hfl.trans (le_trans ?_ (Real.pow_div_factorial_le_exp (A * ℓ) hx (d + 1)))
  rw [le_div_iff₀ hfac, mul_pow]
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left c 0) (pow_nonneg hℓ0 d)) hfac.le) hmul

/-- **The maximal order under a subexponential constant.** Assume the truncated inequality
for $k = 8 \ell$ and $\eta = 1 / (4 \ell)$, and that the constant $C(\ell)$ and the
logarithm of the exceptional degree $b(\ell)$ both grow subexponentially in $\ell$. Then for
every $\delta > 0$ and all large $n$,
$$r(n) \le n^{(\tfrac12 \log 5 + \delta) / \log \log n}.$$
No term $A$ is left: it came from choosing $\ell$ with $C(\ell) < \log n$, and a
subexponential constant lets $\ell$ grow faster than any multiple of $\log \log n$. -/
theorem sumRep_le_rpow_div_log_log_of_isSubexponential {C : ℕ → ℝ} {b : ℕ → ℕ}
    (h : TruncatedVojtaWith C b) (hC : IsSubexponential C)
    (hb : IsSubexponential fun ℓ => Real.log (b ℓ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (sumRep {n | Powerful n} n : ℝ) ≤
      (n : ℝ) ^ ((Real.log 5 / 2 + δ) / Real.log (Real.log n)) := by
  have h2 : (0 : ℝ) < δ / 2 := by positivity
  have key := sumRep_le_rpow_div_log_log_of_truncatedVojtaWith h2 h (hC _ h2) (hb _ h2) h2
  rwa [show δ / 2 + Real.log 5 / 2 + δ / 2 = Real.log 5 / 2 + δ by ring] at key

/-- **The maximal order under a subexponential constant, in the $o(1)$ form.** Under the
hypotheses of `sumRep_le_rpow_div_log_log_of_isSubexponential`,
$$r(n) \le n^{(\tfrac12 \log 5 + o(1)) / \log \log n}.$$
This is the conditional upper bound of this file. The unconditional lower bound of Step 14
has the constant $\log 2$, which is $\tfrac12 \log 5 / \log 2 = 1.16$ times smaller. -/
theorem exists_isLittleO_sumRep_le_of_isSubexponential {C : ℕ → ℝ} {b : ℕ → ℕ}
    (h : TruncatedVojtaWith C b) (hC : IsSubexponential C)
    (hb : IsSubexponential fun ℓ => Real.log (b ℓ)) :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop,
      (sumRep {n | Powerful n} n : ℝ) ≤
        (n : ℝ) ^ ((Real.log 5 / 2 + o n) / Real.log (Real.log n)) :=
  exists_isLittleO_of_eventually_le_rpow_div_log_log (sumRep {n | Powerful n})
    (by positivity)
    fun _ hδ => sumRep_le_rpow_div_log_log_of_isSubexponential h hC hb hδ

end Erdos943
