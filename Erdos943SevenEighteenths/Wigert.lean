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

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Wigert's divisor bound

*Reference:* Wigert, S., *Sur l'ordre de grandeur du nombre des diviseurs d'un entier*.
Ark. Mat. Astron. Fys. 3 (1907), no. 18.

Let $d(n)$ be the number of divisors of $n$. For every $\delta > 0$,
$d(n) \le n^{(\log 2 + \delta) / \log \log n}$ for all large $n$
(`card_divisors_le_rpow_div_log_log`). In $o(1)$ form,
$d(n) \le n^{(\log 2 + o(1)) / \log \log n}$ (`exists_isLittleO_card_divisors_le`). The bound
has no hypothesis.

The explicit form is `card_divisors_le_rpow_mul_pow`: for $s > 0$, the primes $p$ with
$p^s \ge 2$ contribute at most $n^s$ to $d(n)$, and each of the at most $2^{1/s}$ other primes
contributes at most $1 + 2 \log n$. The choice $s = (\log 2 + \delta / 2) / \log \log n$ gives
the bound.

The file carries the machinery in the generality the Vojta development needs. For a
multiplicative $F(n) = \prod_p g(v_p(n))$ with $g(e) \le K^e$ and $g(e) \le 1 + c e$,
`prod_factorization_le_rpow_mul_pow` gives the explicit bound and
`le_rpow_div_log_log_of_le_rpow_mul_pow` turns it into the maximal order $\log K$. Wigert's
bound is the case $K = 2$, and $d(n^2) \le n^{(\log 3 + \delta) / \log \log n}$
(`card_divisors_sq_le_rpow_div_log_log`) the case $K = 3$. Finally
`exists_isLittleO_of_eventually_le_rpow_div_log_log` passes from a bound for every $\delta > 0$
to the $o(1)$ form.
-/

@[expose] public section

open Nat Filter Finset Asymptotics

namespace Erdos943

/-- **The explicit maximal-order bound for a product over the prime factors.** Let
$g(e) \le K^e$ and $g(e) \le 1 + c e$. For $s > 0$, the primes $p$ of $n$ with $p^s \ge K$
contribute at most $n^s$ to $\prod_p g(e_p)$. There are at most $\lceil K^{1/s} \rceil$ other
primes, and each of them contributes at most $1 + 2 c \log n$. -/
lemma prod_factorization_le_rpow_mul_pow {n : ℕ} (hn : n ≠ 0) {s K c : ℝ} (hs : 0 < s)
    (hK : 1 ≤ K) (hc : 0 ≤ c) {g : ℕ → ℝ} (hg1 : ∀ e, 1 ≤ g e) (hgK : ∀ e, g e ≤ K ^ e)
    (hgc : ∀ e, g e ≤ 1 + c * e) :
    ∏ p ∈ n.primeFactors, g (n.factorization p) ≤
      (n : ℝ) ^ s * (1 + 2 * c * Real.log n) ^ ⌈K ^ (1 / s)⌉₊ := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hg0 : ∀ e, (0 : ℝ) ≤ g e := fun e => le_trans zero_le_one (hg1 e)
  have hcl : (0 : ℝ) ≤ 2 * c * Real.log n := mul_nonneg (by linarith) hlog
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have := Nat.prod_factorization_pow_eq_self hn
    rwa [Finsupp.prod, Nat.support_factorization] at this
  rw [← prod_filter_mul_prod_filter_not n.primeFactors (fun p : ℕ => K ≤ (p : ℝ) ^ s)]
  refine mul_le_mul ?_ ?_ (prod_nonneg fun p _ => hg0 _) (by positivity)
  · calc ∏ p ∈ n.primeFactors with K ≤ ((p : ℕ) : ℝ) ^ s, g (n.factorization p)
        ≤ ∏ p ∈ n.primeFactors with K ≤ ((p : ℕ) : ℝ) ^ s,
            ((p : ℝ) ^ n.factorization p) ^ s := by
          refine prod_le_prod₀ (fun p _ => hg0 _) fun p hp => ?_
          have h2 := (mem_filter.1 hp).2
          calc g (n.factorization p) ≤ K ^ n.factorization p := hgK _
            _ ≤ ((p : ℝ) ^ s) ^ n.factorization p := pow_le_pow_left₀ (by linarith) h2 _
            _ = ((p : ℝ) ^ n.factorization p) ^ s := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
                  Real.rpow_mul (by positivity), Real.rpow_natCast]
      _ ≤ ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ s := by
          rw [← prod_filter_mul_prod_filter_not n.primeFactors
            (fun p : ℕ => K ≤ (p : ℝ) ^ s) (fun p : ℕ => ((p : ℝ) ^ n.factorization p) ^ s)]
          refine le_mul_of_one_le_right (prod_nonneg fun p _ => by positivity) ?_
          calc (1 : ℝ) = ∏ _p ∈ n.primeFactors with ¬K ≤ ((_p : ℕ) : ℝ) ^ s, (1 : ℝ) := by
                rw [prod_const_one]
            _ ≤ ∏ p ∈ n.primeFactors with ¬K ≤ ((p : ℕ) : ℝ) ^ s,
                ((p : ℝ) ^ n.factorization p) ^ s := by
                refine prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => ?_
                have hp1 : (1 : ℝ) ≤ p := by
                  exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).one_le
                exact Real.one_le_rpow (one_le_pow₀ hp1) hs.le
      _ = (n : ℝ) ^ s := by
          rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
          congr 1
          exact_mod_cast hprod
  · calc ∏ p ∈ n.primeFactors with ¬K ≤ ((p : ℕ) : ℝ) ^ s, g (n.factorization p)
        ≤ ∏ _p ∈ n.primeFactors with ¬K ≤ ((_p : ℕ) : ℝ) ^ s, (1 + 2 * c * Real.log n) := by
          refine prod_le_prod₀ (fun p _ => hg0 _) fun p hp => ?_
          have hpp := Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
          have h₁ : (n.factorization p : ℝ) * Real.log 2 ≤ Real.log n := by
            have h2 : (2 : ℝ) ^ n.factorization p ≤ n := by
              have : 2 ^ n.factorization p ≤ n :=
                (Nat.pow_le_pow_left hpp.two_le _).trans (Nat.ordProj_le p hn)
              exact_mod_cast this
            have := Real.log_le_log (by positivity) h2
            rwa [Real.log_pow] at this
          have h₂ : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          have h₃ : (n.factorization p : ℝ) ≤ 2 * Real.log n := by
            nlinarith [(n.factorization p).cast_nonneg (α := ℝ)]
          calc g (n.factorization p) ≤ 1 + c * n.factorization p := hgc _
            _ ≤ 1 + 2 * c * Real.log n := by nlinarith
      _ = (1 + 2 * c * Real.log n) ^ #{p ∈ n.primeFactors | ¬K ≤ ((p : ℕ) : ℝ) ^ s} := by
          rw [prod_const]
      _ ≤ (1 + 2 * c * Real.log n) ^ ⌈K ^ (1 / s)⌉₊ := by
          refine pow_le_pow_right₀ (by linarith) ?_
          calc #{p ∈ n.primeFactors | ¬K ≤ ((p : ℕ) : ℝ) ^ s}
              ≤ #(range ⌈K ^ (1 / s)⌉₊) := by
                refine card_le_card fun p hp => ?_
                have h2 := (mem_filter.1 hp).2
                rw [not_le] at h2
                refine mem_range.2 (Nat.lt_ceil.2 ?_)
                calc (p : ℝ) = ((p : ℝ) ^ s) ^ (1 / s) := by
                      rw [← Real.rpow_mul p.cast_nonneg, mul_one_div_cancel hs.ne',
                        Real.rpow_one]
                  _ < K ^ (1 / s) :=
                      Real.rpow_lt_rpow (by positivity) h2 (by positivity)
            _ = ⌈K ^ (1 / s)⌉₊ := card_range _

/-- The explicit form of Wigert's bound, the case $g(e) = e + 1$, $K = 2$ and $c = 1$ of
`prod_factorization_le_rpow_mul_pow`. For $s > 0$, the primes $p$ of $n$ with $p^s \ge 2$
contribute at most $n^s$ to $d(n)$. There are at most $\lceil 2^{1/s} \rceil$ other primes,
and each of them contributes at most $1 + 2 \log n$. -/
lemma card_divisors_le_rpow_mul_pow {n : ℕ} (hn : n ≠ 0) {s : ℝ} (hs : 0 < s) :
    (#n.divisors : ℝ) ≤
      (n : ℝ) ^ s * (1 + 2 * Real.log n) ^ ⌈(2 : ℝ) ^ (1 / s)⌉₊ := by
  have hid : (#n.divisors : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have h := prod_factorization_le_rpow_mul_pow (g := fun e : ℕ => (e : ℝ) + 1) (K := 2)
    (c := 1) hn hs one_le_two zero_le_one
    (fun e => by have : (0 : ℝ) ≤ e := Nat.cast_nonneg e; linarith)
    (fun e => by exact_mod_cast Nat.lt_two_pow_self) (fun e => le_of_eq (by ring))
  have e2 : (1 : ℝ) + 2 * 1 * Real.log n = 1 + 2 * Real.log n := by ring
  rw [hid, ← e2]
  exact h
/-- For $c$ real and $\theta > 0$, $c z^2 \le e^{\theta z}$ for all large $z$. -/
lemma eventually_mul_sq_le_exp (c : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ z : ℝ in atTop, c * z ^ 2 ≤ Real.exp (θ * z) := by
  filter_upwards [(tendsto_exp_mul_div_rpow_atTop 2 θ hθ).eventually_ge_atTop c,
    eventually_gt_atTop 0] with z hz hz0
  rw [Real.rpow_two, le_div_iff₀ (by positivity)] at hz
  exact hz

lemma tendsto_log_log_natCast_atTop :
    Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- If $\log \log n \ge 1$, then $\log n > 0$, $n > 0$, and $e^{\log \log n} = \log n$. -/
lemma exp_log_log_eq {n : ℕ} (hz : 1 ≤ Real.log (Real.log n)) :
    0 < Real.log n ∧ Real.exp (Real.log (Real.log n)) = Real.log n ∧ (0 : ℝ) < n := by
  have hL : 0 < Real.log n := by
    refine lt_of_le_of_ne (Real.log_natCast_nonneg n) fun h => ?_
    rw [← h, Real.log_zero] at hz
    linarith
  refine ⟨hL, Real.exp_log hL, ?_⟩
  refine Nat.cast_pos.2 (Nat.pos_of_ne_zero ?_)
  rintro rfl
  simp at hL

/-- **From the explicit bound to the maximal order.** If $F(n) \le n^s (1 + M \log n)
^{\lceil K^{1/s} \rceil}$ for every $s > 0$, then $F(n) \le n^{(\log K + \delta)/\log\log n}$
for all large $n$. The proof takes $s = (\log K + \delta / 2) / \log \log n$. -/
lemma le_rpow_div_log_log_of_le_rpow_mul_pow {F : ℕ → ℝ} {K M : ℝ} (hK : 1 < K) (hM : 0 ≤ M)
    (hF : ∀ n : ℕ, n ≠ 0 → ∀ s : ℝ, 0 < s →
      F n ≤ (n : ℝ) ^ s * (1 + M * Real.log n) ^ ⌈K ^ (1 / s)⌉₊)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, F n ≤ (n : ℝ) ^ ((Real.log K + δ) / Real.log (Real.log n)) := by
  have hlK : 0 < Real.log K := Real.log_pos hK
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = δ / 2 / (Real.log K + δ / 2) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one (by positivity)]
    linarith
  filter_upwards [tendsto_log_log_natCast_atTop.eventually_ge_atTop 1,
    tendsto_log_log_natCast_atTop.eventually_ge_atTop (M + 1),
    tendsto_log_log_natCast_atTop.eventually (eventually_mul_sq_le_exp (8 / δ) hθ0)]
    with n hz1 hzM hz2
  obtain ⟨hL, hLz, hn0⟩ := exp_log_log_eq hz1
  have hn : n ≠ 0 := by exact_mod_cast hn0.ne'
  have hpow : ∀ c : ℝ, (n : ℝ) ^ c = Real.exp (c * Real.log n) := fun c => by
    rw [Real.rpow_def_of_pos hn0, mul_comm]
  have hmain := hF n hn
  generalize Real.log (n : ℝ) = L at *
  generalize Real.log L = z at *
  have hz0 : 0 < z := by linarith
  have hML : (0 : ℝ) ≤ M * L := mul_nonneg hM hL.le
  have hs0 : 0 < (Real.log K + δ / 2) / z := by positivity
  have hKne : Real.log K + δ / 2 ≠ 0 := by positivity
  have hT : K ^ (1 / ((Real.log K + δ / 2) / z)) = Real.exp ((1 - θ) * z) := by
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < K)]
    congr 1
    rw [hθ]
    field_simp
    ring
  have hT1 : 1 ≤ Real.exp ((1 - θ) * z) :=
    Real.one_le_exp (mul_nonneg (by linarith) hz0.le)
  have hceil : (⌈Real.exp ((1 - θ) * z)⌉₊ : ℝ) ≤ 2 * Real.exp ((1 - θ) * z) := by
    have := Nat.ceil_lt_add_one (Real.exp_pos ((1 - θ) * z)).le
    linarith
  have hzL : z + 1 ≤ L := by
    rw [← hLz]
    exact Real.add_one_le_exp z
  have hL2 : 2 ≤ L := by linarith
  have h3 : 1 + M * L ≤ Real.exp (2 * z) := by
    have e : Real.exp (2 * z) = L * L := by
      rw [← hLz, ← Real.exp_add]
      congr 1
      ring
    rw [e]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ L - (M + 2) by linarith)
      (show (0 : ℝ) ≤ L by linarith)]
  have hLT : L = Real.exp (θ * z) * Real.exp ((1 - θ) * z) := by
    rw [← hLz, ← Real.exp_add]
    congr 1
    ring
  have h6 : 4 * z * Real.exp ((1 - θ) * z) ≤ δ / 2 * (L / z) := by
    have h₁ : 4 * z ^ 2 ≤ δ / 2 * Real.exp (θ * z) := by
      have h₂ := mul_le_mul_of_nonneg_left hz2 (show (0 : ℝ) ≤ δ / 2 by positivity)
      have e : δ / 2 * (8 / δ * z ^ 2) = 4 * z ^ 2 := by
        field_simp
        ring
      linarith
    calc 4 * z * Real.exp ((1 - θ) * z) = 4 * z ^ 2 * Real.exp ((1 - θ) * z) / z := by
          field_simp
      _ ≤ δ / 2 * Real.exp (θ * z) * Real.exp ((1 - θ) * z) / z := by gcongr
      _ = δ / 2 * (L / z) := by
          rw [hLT]
          ring
  have hpowle : (1 + M * L) ^ ⌈K ^ (1 / ((Real.log K + δ / 2) / z))⌉₊ ≤
      Real.exp (δ / 2 * (L / z)) := by
    rw [hT]
    calc (1 + M * L) ^ ⌈Real.exp ((1 - θ) * z)⌉₊
        ≤ Real.exp (2 * z) ^ ⌈Real.exp ((1 - θ) * z)⌉₊ :=
          pow_le_pow_left₀ (by linarith) h3 _
      _ = Real.exp ((⌈Real.exp ((1 - θ) * z)⌉₊ : ℝ) * (2 * z)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (δ / 2 * (L / z)) := by
          refine Real.exp_le_exp.2 (le_trans ?_ h6)
          calc (⌈Real.exp ((1 - θ) * z)⌉₊ : ℝ) * (2 * z)
              ≤ 2 * Real.exp ((1 - θ) * z) * (2 * z) := by gcongr
            _ = 4 * z * Real.exp ((1 - θ) * z) := by ring
  calc F n
      ≤ (n : ℝ) ^ ((Real.log K + δ / 2) / z) *
          (1 + M * L) ^ ⌈K ^ (1 / ((Real.log K + δ / 2) / z))⌉₊ := hmain _ hs0
    _ ≤ Real.exp ((Real.log K + δ / 2) / z * L) * Real.exp (δ / 2 * (L / z)) := by
        rw [hpow]
        exact mul_le_mul_of_nonneg_left hpowle (Real.exp_pos _).le
    _ = (n : ℝ) ^ ((Real.log K + δ) / z) := by
        rw [hpow, ← Real.exp_add]
        congr 1
        field_simp
        ring

/-- **Wigert's bound.** For every $\delta > 0$ and all large $n$,
$d(n) \le n^{(\log 2 + \delta) / \log \log n}$. -/
theorem card_divisors_le_rpow_div_log_log {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (#n.divisors : ℝ) ≤ (n : ℝ) ^ ((Real.log 2 + δ) / Real.log (Real.log n)) :=
  le_rpow_div_log_log_of_le_rpow_mul_pow (K := 2) (M := 2) one_lt_two (by norm_num)
    (fun n hn s hs => card_divisors_le_rpow_mul_pow hn hs) hδ

/-- $d(n^2) = \prod_p (2 e_p + 1)$, so `prod_factorization_le_rpow_mul_pow` applies with
$K = 3$ and $c = 2$. -/
lemma card_divisors_sq_le_rpow_mul_pow {n : ℕ} (hn : n ≠ 0) {s : ℝ} (hs : 0 < s) :
    (#(n ^ 2).divisors : ℝ) ≤ (n : ℝ) ^ s * (1 + 4 * Real.log n) ^ ⌈(3 : ℝ) ^ (1 / s)⌉₊ := by
  have hid : (#(n ^ 2).divisors : ℝ) =
      ∏ p ∈ n.primeFactors, (2 * (n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors (pow_ne_zero 2 hn), Nat.primeFactors_pow n two_ne_zero]
    push_cast
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [Nat.factorization_pow]
  have h3 : ∀ e : ℕ, 2 * (e : ℝ) + 1 ≤ 3 ^ e := by
    intro e
    induction e with
    | zero => norm_num
    | succ k ih =>
        have he : (3 : ℝ) ^ (k + 1) = 3 * 3 ^ k := by ring
        rw [he]
        push_cast
        linarith
  have h := prod_factorization_le_rpow_mul_pow (g := fun e : ℕ => 2 * (e : ℝ) + 1) (K := 3)
    (c := 2) hn hs (by norm_num) (by norm_num)
    (fun e => by have : (0 : ℝ) ≤ e := Nat.cast_nonneg e; linarith) h3
    (fun e => le_of_eq (by ring))
  have e2 : (1 : ℝ) + 2 * 2 * Real.log n = 1 + 4 * Real.log n := by ring
  rw [hid, ← e2]
  exact h

/-- **The maximal order of $d(n^2)$.** For every $\delta > 0$ and all large $n$,
$d(n^2) \le n^{(\log 3 + \delta) / \log \log n}$. The constant $\log 3$ comes from
$d(p^2) = 3$. It is smaller than the $2 \log 2$ that the bound $d(n^2) \le d(n)^2$ and
Wigert's bound give. -/
theorem card_divisors_sq_le_rpow_div_log_log {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (#(n ^ 2).divisors : ℝ) ≤ (n : ℝ) ^ ((Real.log 3 + δ) / Real.log (Real.log n)) :=
  le_rpow_div_log_log_of_le_rpow_mul_pow (K := 3) (M := 4) (by norm_num) (by norm_num)
    (fun n hn s hs => card_divisors_sq_le_rpow_mul_pow hn hs) hδ

/-- If $f(n) \le n^{(K + \delta) / \log \log n}$ for every $\delta > 0$ and all large $n$,
then $f(n) \le n^{(K + o(1)) / \log \log n}$. -/
lemma exists_isLittleO_of_eventually_le_rpow_div_log_log (f : ℕ → ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (f n : ℝ) ≤ (n : ℝ) ^ ((K + δ) / Real.log (Real.log n))) :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop,
      (f n : ℝ) ≤ (n : ℝ) ^ ((K + o n) / Real.log (Real.log n)) := by
  refine ⟨fun n =>
    max 0 (Real.log (f n) * Real.log (Real.log n) / Real.log n - K), ?_, ?_⟩
  · rw [show (1 : ℕ → ℝ) = fun _ => 1 from rfl, isLittleO_one_iff, Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hf (δ / 2) (by positivity)).and
      (tendsto_log_log_natCast_atTop.eventually_ge_atTop 1))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hfn, hz1⟩ := hN n hn
    obtain ⟨hL, -, hn0⟩ := exp_log_log_eq hz1
    have hz0 : 0 < Real.log (Real.log n) := by linarith
    simp only [Real.dist_eq, sub_zero]
    rw [abs_of_nonneg (le_max_left _ _), max_lt_iff]
    refine ⟨hδ, ?_⟩
    have h₁ : Real.log (f n) * Real.log (Real.log n) / Real.log n ≤ K + δ / 2 := by
      rcases Nat.eq_zero_or_pos (f n) with h0 | hpos
      · simp only [h0, Nat.cast_zero, Real.log_zero, zero_mul, zero_div]
        linarith
      · have hpos' : (0 : ℝ) < f n := by exact_mod_cast hpos
        have h₂ := Real.log_le_log hpos' hfn
        rw [Real.log_rpow hn0] at h₂
        rw [div_le_iff₀ hL]
        calc Real.log (f n) * Real.log (Real.log n)
            ≤ (K + δ / 2) / Real.log (Real.log n) * Real.log n * Real.log (Real.log n) :=
              mul_le_mul_of_nonneg_right h₂ hz0.le
          _ = (K + δ / 2) * Real.log n := by field_simp
    linarith
  · filter_upwards [tendsto_log_log_natCast_atTop.eventually_ge_atTop 1] with n hz1
    obtain ⟨hL, -, hn0⟩ := exp_log_log_eq hz1
    have hz0 : 0 < Real.log (Real.log n) := by linarith
    rcases Nat.eq_zero_or_pos (f n) with h0 | hpos
    · rw [h0, Nat.cast_zero]
      positivity
    · have hpos' : (0 : ℝ) < f n := by exact_mod_cast hpos
      have h := le_max_right 0 (Real.log (f n) * Real.log (Real.log n) / Real.log n - K)
      have h' : Real.log (f n) * Real.log (Real.log n) / Real.log n ≤
          K + max 0 (Real.log (f n) * Real.log (Real.log n) / Real.log n - K) := by linarith
      rw [div_le_iff₀ hL] at h'
      calc (f n : ℝ) = Real.exp (Real.log (f n)) := (Real.exp_log hpos').symm
        _ ≤ Real.exp (Real.log n *
            ((K + max 0 (Real.log (f n) * Real.log (Real.log n) / Real.log n - K)) /
              Real.log (Real.log n))) := by
            refine Real.exp_le_exp.2 ?_
            rw [← mul_div_assoc, le_div_iff₀ hz0]
            linarith
        _ = (n : ℝ) ^ ((K + max 0 (Real.log (f n) * Real.log (Real.log n) / Real.log n - K)) /
            Real.log (Real.log n)) := (Real.rpow_def_of_pos hn0 _).symm

/-- Wigert's bound in the form $d(n) \le n^{(\log 2 + o(1)) / \log \log n}$. -/
theorem exists_isLittleO_card_divisors_le :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop,
      (#n.divisors : ℝ) ≤ (n : ℝ) ^ ((Real.log 2 + o n) / Real.log (Real.log n)) :=
  exists_isLittleO_of_eventually_le_rpow_div_log_log (fun n => #n.divisors)
    (Real.log_pos one_lt_two).le fun _ hδ => card_divisors_le_rpow_div_log_log hδ

end Erdos943
