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
-/

@[expose] public section

open Nat Filter Finset Asymptotics

namespace Erdos943

/-- The explicit form of Wigert's bound. For $s > 0$, the primes $p$ of $n$ with
$p^s \ge 2$ contribute at most $n^s$ to $d(n)$. There are at most $\lceil 2^{1/s} \rceil$
other primes, and each of them contributes at most $1 + 2 \log n$. -/
lemma card_divisors_le_rpow_mul_pow {n : ℕ} (hn : n ≠ 0) {s : ℝ} (hs : 0 < s) :
    (#n.divisors : ℝ) ≤
      (n : ℝ) ^ s * (1 + 2 * Real.log n) ^ ⌈(2 : ℝ) ^ (1 / s)⌉₊ := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have := Nat.prod_factorization_pow_eq_self hn
    rwa [Finsupp.prod, Nat.support_factorization] at this
  rw [Nat.card_divisors hn]
  push_cast
  rw [← prod_filter_mul_prod_filter_not n.primeFactors (fun p : ℕ => (2 : ℝ) ≤ (p : ℝ) ^ s)]
  refine mul_le_mul ?_ ?_ (prod_nonneg fun p _ => by positivity) (by positivity)
  · calc ∏ p ∈ n.primeFactors with (2 : ℝ) ≤ ((p : ℕ) : ℝ) ^ s, ((n.factorization p : ℝ) + 1)
        ≤ ∏ p ∈ n.primeFactors with (2 : ℝ) ≤ ((p : ℕ) : ℝ) ^ s,
            ((p : ℝ) ^ n.factorization p) ^ s := by
          refine prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
          have h2 := (mem_filter.1 hp).2
          calc ((n.factorization p : ℝ) + 1) ≤ (2 : ℝ) ^ n.factorization p := by
                exact_mod_cast Nat.lt_two_pow_self
            _ ≤ ((p : ℝ) ^ s) ^ n.factorization p := pow_le_pow_left₀ (by norm_num) h2 _
            _ = ((p : ℝ) ^ n.factorization p) ^ s := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
                  Real.rpow_mul (by positivity), Real.rpow_natCast]
      _ ≤ ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ s := by
          rw [← prod_filter_mul_prod_filter_not n.primeFactors
            (fun p : ℕ => (2 : ℝ) ≤ (p : ℝ) ^ s) (fun p : ℕ => ((p : ℝ) ^ n.factorization p) ^ s)]
          refine le_mul_of_one_le_right (prod_nonneg fun p _ => by positivity) ?_
          calc (1 : ℝ) = ∏ _p ∈ n.primeFactors with ¬(2 : ℝ) ≤ ((_p : ℕ) : ℝ) ^ s, (1 : ℝ) := by
                rw [prod_const_one]
            _ ≤ ∏ p ∈ n.primeFactors with ¬(2 : ℝ) ≤ ((p : ℕ) : ℝ) ^ s,
                ((p : ℝ) ^ n.factorization p) ^ s := by
                refine prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => ?_
                have hp1 : (1 : ℝ) ≤ p := by
                  exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).one_le
                exact Real.one_le_rpow (one_le_pow₀ hp1) hs.le
      _ = (n : ℝ) ^ s := by
          rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
          congr 1
          exact_mod_cast hprod
  · calc ∏ p ∈ n.primeFactors with ¬(2 : ℝ) ≤ ((p : ℕ) : ℝ) ^ s, ((n.factorization p : ℝ) + 1)
        ≤ ∏ _p ∈ n.primeFactors with ¬(2 : ℝ) ≤ ((_p : ℕ) : ℝ) ^ s, (1 + 2 * Real.log n) := by
          refine prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
          have hpp := Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
          have h₁ : (n.factorization p : ℝ) * Real.log 2 ≤ Real.log n := by
            have h2 : (2 : ℝ) ^ n.factorization p ≤ n := by
              have : 2 ^ n.factorization p ≤ n :=
                (Nat.pow_le_pow_left hpp.two_le _).trans (Nat.ordProj_le p hn)
              exact_mod_cast this
            have := Real.log_le_log (by positivity) h2
            rwa [Real.log_pow] at this
          have h₂ : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          nlinarith [(n.factorization p).cast_nonneg (α := ℝ)]
      _ = (1 + 2 * Real.log n) ^ #{p ∈ n.primeFactors | ¬(2 : ℝ) ≤ ((p : ℕ) : ℝ) ^ s} := by
          rw [prod_const]
      _ ≤ (1 + 2 * Real.log n) ^ ⌈(2 : ℝ) ^ (1 / s)⌉₊ := by
          refine pow_le_pow_right₀ (by linarith) ?_
          calc #{p ∈ n.primeFactors | ¬(2 : ℝ) ≤ ((p : ℕ) : ℝ) ^ s}
              ≤ #(range ⌈(2 : ℝ) ^ (1 / s)⌉₊) := by
                refine card_le_card fun p hp => ?_
                have h2 := (mem_filter.1 hp).2
                rw [not_le] at h2
                refine mem_range.2 (Nat.lt_ceil.2 ?_)
                calc (p : ℝ) = ((p : ℝ) ^ s) ^ (1 / s) := by
                      rw [← Real.rpow_mul p.cast_nonneg, mul_one_div_cancel hs.ne',
                        Real.rpow_one]
                  _ < (2 : ℝ) ^ (1 / s) :=
                      Real.rpow_lt_rpow (by positivity) h2 (by positivity)
            _ = ⌈(2 : ℝ) ^ (1 / s)⌉₊ := card_range _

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

/-- **Wigert's bound.** For every $\delta > 0$ and all large $n$,
$d(n) \le n^{(\log 2 + \delta) / \log \log n}$. -/
theorem card_divisors_le_rpow_div_log_log {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (#n.divisors : ℝ) ≤ (n : ℝ) ^ ((Real.log 2 + δ) / Real.log (Real.log n)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = δ / 2 / (Real.log 2 + δ / 2) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one (by positivity)]
    linarith
  filter_upwards [tendsto_log_log_natCast_atTop.eventually_ge_atTop 1,
    tendsto_log_log_natCast_atTop.eventually (eventually_mul_sq_le_exp (12 / δ) hθ0)]
    with n hz1 hz2
  obtain ⟨hL, hLz, hn0⟩ := exp_log_log_eq hz1
  have hn : n ≠ 0 := by exact_mod_cast hn0.ne'
  have hpow : ∀ c : ℝ, (n : ℝ) ^ c = Real.exp (c * Real.log n) := fun c => by
    rw [Real.rpow_def_of_pos hn0, mul_comm]
  have hmain : ∀ s : ℝ, 0 < s → (#n.divisors : ℝ) ≤
      (n : ℝ) ^ s * (1 + 2 * Real.log n) ^ ⌈(2 : ℝ) ^ (1 / s)⌉₊ := fun s hs =>
    card_divisors_le_rpow_mul_pow hn hs
  generalize Real.log (n : ℝ) = L at *
  generalize Real.log L = z at *
  have hz0 : 0 < z := by linarith
  have hs0 : 0 < (Real.log 2 + δ / 2) / z := by positivity
  have hT : (2 : ℝ) ^ (1 / ((Real.log 2 + δ / 2) / z)) = Real.exp ((1 - θ) * z) := by
    rw [Real.rpow_def_of_pos two_pos]
    congr 1
    rw [hθ]
    field_simp
    ring
  have hT1 : 1 ≤ Real.exp ((1 - θ) * z) :=
    Real.one_le_exp (mul_nonneg (by linarith) hz0.le)
  have hceil : (⌈Real.exp ((1 - θ) * z)⌉₊ : ℝ) ≤ 2 * Real.exp ((1 - θ) * z) := by
    have := Nat.ceil_lt_add_one (Real.exp_pos ((1 - θ) * z)).le
    linarith
  have hL2 : 2 ≤ L := by
    rw [← hLz]
    linarith [Real.add_one_le_exp z]
  have h3 : 1 + 2 * L ≤ Real.exp (3 * z) := by
    have e : Real.exp (3 * z) = L * Real.exp (2 * z) := by
      rw [← hLz, ← Real.exp_add]
      congr 1
      ring
    have h₁ : 3 ≤ Real.exp (2 * z) := by linarith [Real.add_one_le_exp (2 * z)]
    rw [e]
    calc 1 + 2 * L ≤ L * 3 := by linarith
      _ ≤ L * Real.exp (2 * z) := mul_le_mul_of_nonneg_left h₁ hL.le
  have hLT : L = Real.exp (θ * z) * Real.exp ((1 - θ) * z) := by
    rw [← hLz, ← Real.exp_add]
    congr 1
    ring
  have h6 : 6 * z * Real.exp ((1 - θ) * z) ≤ δ / 2 * (L / z) := by
    have h₁ : 6 * z ^ 2 ≤ δ / 2 * Real.exp (θ * z) := by
      have h₂ := mul_le_mul_of_nonneg_left hz2 (show (0 : ℝ) ≤ δ / 2 by positivity)
      have e : δ / 2 * (12 / δ * z ^ 2) = 6 * z ^ 2 := by
        field_simp
        ring
      linarith
    calc 6 * z * Real.exp ((1 - θ) * z) = 6 * z ^ 2 * Real.exp ((1 - θ) * z) / z := by
          field_simp
      _ ≤ δ / 2 * Real.exp (θ * z) * Real.exp ((1 - θ) * z) / z := by gcongr
      _ = δ / 2 * (L / z) := by
          rw [hLT]
          ring
  have hpowle : (1 + 2 * L) ^ ⌈(2 : ℝ) ^ (1 / ((Real.log 2 + δ / 2) / z))⌉₊ ≤
      Real.exp (δ / 2 * (L / z)) := by
    rw [hT]
    calc (1 + 2 * L) ^ ⌈Real.exp ((1 - θ) * z)⌉₊
        ≤ Real.exp (3 * z) ^ ⌈Real.exp ((1 - θ) * z)⌉₊ :=
          pow_le_pow_left₀ (by linarith) h3 _
      _ = Real.exp ((⌈Real.exp ((1 - θ) * z)⌉₊ : ℝ) * (3 * z)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (δ / 2 * (L / z)) := by
          refine Real.exp_le_exp.2 (le_trans ?_ h6)
          calc (⌈Real.exp ((1 - θ) * z)⌉₊ : ℝ) * (3 * z)
              ≤ 2 * Real.exp ((1 - θ) * z) * (3 * z) := by gcongr
            _ = 6 * z * Real.exp ((1 - θ) * z) := by ring
  calc (#n.divisors : ℝ)
      ≤ (n : ℝ) ^ ((Real.log 2 + δ / 2) / z) *
          (1 + 2 * L) ^ ⌈(2 : ℝ) ^ (1 / ((Real.log 2 + δ / 2) / z))⌉₊ := hmain _ hs0
    _ ≤ Real.exp ((Real.log 2 + δ / 2) / z * L) * Real.exp (δ / 2 * (L / z)) := by
        rw [hpow]
        exact mul_le_mul_of_nonneg_left hpowle (Real.exp_pos _).le
    _ = (n : ℝ) ^ ((Real.log 2 + δ) / z) := by
        rw [hpow, ← Real.exp_add]
        congr 1
        ring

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
