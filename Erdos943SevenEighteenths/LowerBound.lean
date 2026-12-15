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
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Erdős Problem 943: a lower bound for $r(n)$ from sums of two squares

*Reference:* [erdosproblems.com/943](https://www.erdosproblems.com/943)

Let $r(n) = 1_A \ast 1_A(n)$ for the set $A$ of powerful numbers. This file proves without
hypotheses that $r(n)$ is often large. For every $\delta > 0$, infinitely many $n$ satisfy
$r(n) \ge n^{(\log 2 - \delta) / \log \log n}$
(`frequently_rpow_log_two_div_log_log_le_sumRep`). The weaker form with the constant
$\log 2 / 3$ is `frequently_rpow_log_two_div_three_div_log_log_le_sumRep`. So the bound
$r(n) \le n^{o(1)}$ of Erdős Problem 943 cannot be improved to $r(n) \le n^{c / \log \log n}$
with $c < \log 2$.

1. Let $q$ be a product of $k \ge 1$ distinct primes $p \equiv 1 \pmod 4$. There are at least
   $2^k$ residues $i$ modulo $q$ with $i^2 \equiv -1$ (`sqrtNegOne`,
   `two_pow_card_le_card_sqrtNegOne`). Each prime gives two roots (`two_le_card_sqrtNegOne`).
   The Chinese remainder theorem combines them (`card_sqrtNegOne_mul_le`).
2. Thue's lemma: for each root $i$ there are $a, b$ with $a^2 + b^2 = q$ and
   $b \equiv \pm i a \pmod q$ (`exists_sq_add_sq_eq_of_dvd_sq_add_one`). The proof is the
   pigeonhole principle on the residues of $b - i a$ for $0 \le a, b \le \sqrt q$.
3. Since $q$ is squarefree, $\gcd(a, q) = 1$ (`coprime_of_sq_add_sq_eq`). So $(a, b)$
   determines $i$ up to sign (`eq_or_eq_sub_of_dvd`). Squares are powerful, so
   $2^k \le 2 r(q)$ (`card_sqrtNegOne_le_two_mul_sumRep`, `two_pow_card_le_two_mul_sumRep`).
4. Let $p_k$ be the $k$-th prime $p \equiv 1 \pmod 4$, counted from $k = 0$
   (`primeOneModFour`). For every $\eta > 0$, $p_k \le k^{1 + \eta}$ for infinitely many $k$
   (`frequently_primeOneModFour_le`). Otherwise $\sum_k \log p_k / p_k$ converges. This
   contradicts `ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div`.
5. Let $n = p_0 \cdots p_{k-1}$ for such a $k$ (`primorialOneModFour`). Then
   $k \le \log n \le (1 + \eta) k \log k$. With $\eta = \delta / 2$ and $k$ large this gives
   $r(n) \ge 2^{k-1} \ge n^{(\log 2 - \delta) / \log \log n}$.
-/

@[expose] public section

open AdditiveCombinatorics Nat Filter Finset Asymptotics

namespace Erdos943

/-- The square roots of $-1$ modulo $q$, as residues in $[0, q)$. -/
def sqrtNegOne (q : ℕ) : Finset ℕ := {i ∈ range q | q ∣ i ^ 2 + 1}

lemma mem_sqrtNegOne {q i : ℕ} : i ∈ sqrtNegOne q ↔ i < q ∧ q ∣ i ^ 2 + 1 := by
  simp [sqrtNegOne]

/-- A prime $p \equiv 1 \pmod 4$ has at least two square roots of $-1$ modulo $p$. -/
lemma two_le_card_sqrtNegOne {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) :
    2 ≤ #(sqrtNegOne p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).2 (by omega)
  have hval : ((c.val : ℕ) : ZMod p) = c := ZMod.natCast_zmod_val c
  have hlt : c.val < p := ZMod.val_lt c
  have h₁ : p ∣ c.val ^ 2 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hval]
    linear_combination -hc
  have hpos : 0 < c.val := by
    rcases Nat.eq_zero_or_pos c.val with h0 | h0
    · rw [h0] at h₁
      have := Nat.le_of_dvd (by norm_num) h₁
      have := hp.two_le
      omega
    · exact h0
  have h₂ : p ∣ (p - c.val) ^ 2 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast [Nat.cast_sub hlt.le]
    rw [hval, ZMod.natCast_self]
    linear_combination -hc
  have hne : c.val ≠ p - c.val := by omega
  calc 2 = #({c.val, p - c.val} : Finset ℕ) := (card_pair hne).symm
    _ ≤ #(sqrtNegOne p) := card_le_card (by
        intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · exact mem_sqrtNegOne.2 ⟨hlt, h₁⟩
        · rw [mem_singleton.1 hi]
          exact mem_sqrtNegOne.2 ⟨by omega, h₂⟩)

/-- By the Chinese remainder theorem, the number of square roots of $-1$ is supermultiplicative
on coprime moduli. -/
lemma card_sqrtNegOne_mul_le {m n : ℕ} (h : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0) :
    #(sqrtNegOne m) * #(sqrtNegOne n) ≤ #(sqrtNegOne (m * n)) := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun x : ℕ × ℕ => (Nat.chineseRemainder h x.1 x.2 : ℕ)) ?_ ?_
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := mem_product.1 (mem_coe.1 hx)
    obtain ⟨-, h₁⟩ := mem_sqrtNegOne.1 hx₁
    obtain ⟨-, h₂⟩ := mem_sqrtNegOne.1 hx₂
    obtain ⟨k₁, k₂⟩ := (Nat.chineseRemainder h x.1 x.2).2
    refine mem_coe.2 (mem_sqrtNegOne.2 ⟨Nat.chineseRemainder_lt_mul h _ _ hm hn,
      h.mul_dvd_of_dvd_of_dvd ?_ ?_⟩)
    · exact Nat.modEq_zero_iff_dvd.1
        (((k₁.pow 2).add_right 1).trans (Nat.modEq_zero_iff_dvd.2 h₁))
    · exact Nat.modEq_zero_iff_dvd.1
        (((k₂.pow 2).add_right 1).trans (Nat.modEq_zero_iff_dvd.2 h₂))
  · intro x hx y hy hxy
    obtain ⟨hx₁, hx₂⟩ := mem_product.1 (mem_coe.1 hx)
    obtain ⟨hy₁, hy₂⟩ := mem_product.1 (mem_coe.1 hy)
    obtain ⟨a₁, a₂⟩ := (Nat.chineseRemainder h x.1 x.2).2
    obtain ⟨b₁, b₂⟩ := (Nat.chineseRemainder h y.1 y.2).2
    simp only at hxy
    rw [hxy] at a₁ a₂
    exact Prod.ext
      ((a₁.symm.trans b₁).eq_of_lt_of_lt (mem_sqrtNegOne.1 hx₁).1 (mem_sqrtNegOne.1 hy₁).1)
      ((a₂.symm.trans b₂).eq_of_lt_of_lt (mem_sqrtNegOne.1 hx₂).1 (mem_sqrtNegOne.1 hy₂).1)

/-- A product of $k$ distinct primes $p \equiv 1 \pmod 4$ has at least $2^k$ square roots of
$-1$. -/
lemma two_pow_card_le_card_sqrtNegOne (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 1) :
    2 ^ #S ≤ #(sqrtNegOne (∏ p ∈ S, p)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sqrtNegOne]
  | insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ r ∈ S, r.Prime ∧ r % 4 = 1 := fun r hr => hS r (mem_insert_of_mem hr)
    have hco : p.Coprime (∏ r ∈ S, r) := Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hp.1 (hS' r hr).1).2 fun h => hpS (h ▸ hr)
    rw [prod_insert hpS, card_insert_of_notMem hpS, pow_succ']
    exact (Nat.mul_le_mul (two_le_card_sqrtNegOne hp.1 hp.2) (ih hS')).trans
      (card_sqrtNegOne_mul_le hco hp.1.ne_zero
        (prod_ne_zero_iff.2 fun r hr => (hS' r hr).1.ne_zero))

lemma squarefree_prod_of_prime (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  refine squarefree_prod_of_pairwise_isCoprime ?_ fun p hp => (hS p hp).squarefree
  intro p hp r hr hpr
  exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hS p hp) (hS r hr)).2 hpr)

/-- Thue's lemma. If $q > 1$ is squarefree and $i^2 \equiv -1 \pmod q$, then $q = a^2 + b^2$
with $b \equiv \pm i a \pmod q$. -/
lemma exists_sq_add_sq_eq_of_dvd_sq_add_one {q i : ℕ} (hq : Squarefree q) (hq1 : 1 < q)
    (hi : q ∣ i ^ 2 + 1) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = q ∧ ((q : ℤ) ∣ b - i * a ∨ (q : ℤ) ∣ b + i * a) := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = Nat.sqrt q := ⟨_, rfl⟩
  have hs₁ : s ^ 2 < q := by
    refine lt_of_le_of_ne (hs ▸ Nat.sqrt_le' q) fun h => ?_
    have h1 : IsUnit s := hq s ⟨1, by rw [mul_one, ← h, sq]⟩
    rw [Nat.isUnit_iff] at h1
    rw [h1] at h
    omega
  have hs₂ : q < (s + 1) ^ 2 := hs ▸ Nat.lt_succ_sqrt' q
  have hq0 : (0 : ℤ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨x, hx, y, hy, hxy, hf⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (s + 1) ×ˢ range (s + 1)) (t := Ico (0 : ℤ) q)
    (f := fun x : ℕ × ℕ => ((x.2 : ℤ) - i * x.1) % q)
    (by
      rw [Int.card_Ico, card_product, card_range, sub_zero, Int.toNat_natCast]
      calc q < (s + 1) ^ 2 := hs₂
        _ = (s + 1) * (s + 1) := sq _)
    (fun x _ => mem_coe.2 (mem_Ico.2 ⟨Int.emod_nonneg _ hq0.ne', Int.emod_lt_of_pos _ hq0⟩))
  obtain ⟨hx₁, hx₂⟩ := mem_product.1 hx
  obtain ⟨hy₁, hy₂⟩ := mem_product.1 hy
  rw [mem_range] at hx₁ hx₂ hy₁ hy₂
  have hdvd : (q : ℤ) ∣ ((y.2 : ℤ) - i * y.1) - ((x.2 : ℤ) - i * x.1) := Int.ModEq.dvd hf
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = (y.1 : ℤ) - x.1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = (y.2 : ℤ) - x.2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : (q : ℤ) ∣ v - i * u := by
    have e : v - i * u = ((y.2 : ℤ) - i * y.1) - ((x.2 : ℤ) - i * x.1) := by
      rw [hu, hv]
      ring
    rw [e]
    exact hdvd
  have hu' : u.natAbs ≤ s := by omega
  have hv' : v.natAbs ≤ s := by omega
  refine ⟨u.natAbs, v.natAbs, ?_, ?_⟩
  · refine Nat.eq_of_dvd_of_lt_two_mul ?_ ?_ ?_
    · intro h0
      have h₁ : u.natAbs = 0 := by
        by_contra hne
        have : 0 < u.natAbs ^ 2 := by positivity
        omega
      have h₂ : v.natAbs = 0 := by
        by_contra hne
        have : 0 < v.natAbs ^ 2 := by positivity
        omega
      exact hxy (Prod.ext (by omega) (by omega))
    · rw [← Int.natCast_dvd_natCast]
      obtain ⟨d, hd⟩ := Int.natCast_dvd_natCast.2 hi
      push_cast at hd ⊢
      rw [sq_abs, sq_abs]
      exact ⟨c * (v + i * u) + d * u ^ 2, by linear_combination (v + i * u) * hc + u ^ 2 * hd⟩
    · calc u.natAbs ^ 2 + v.natAbs ^ 2 ≤ s ^ 2 + s ^ 2 :=
          Nat.add_le_add (Nat.pow_le_pow_left hu' 2) (Nat.pow_le_pow_left hv' 2)
        _ < 2 * q := by omega
  · rw [Int.natCast_natAbs, Int.natCast_natAbs]
    rcases abs_choice u with h | h <;> rcases abs_choice v with h' | h' <;> rw [h, h']
    · exact Or.inl ⟨c, by linear_combination hc⟩
    · exact Or.inr ⟨-c, by linear_combination -hc⟩
    · exact Or.inr ⟨c, by linear_combination hc⟩
    · exact Or.inl ⟨-c, by linear_combination -hc⟩

lemma coprime_of_sq_add_sq_eq {a b q : ℕ} (hq : Squarefree q) (h : a ^ 2 + b ^ 2 = q) :
    a.Coprime q := by
  by_contra hco
  obtain ⟨p, hp, hpa, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.1 hco
  have hpb : p ∣ b :=
    hp.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow hpa two_ne_zero)).1 (h ▸ hpq))
  refine Nat.squarefree_iff_prime_squarefree.1 hq p hp ?_
  rw [← h, sq, sq]
  exact dvd_add (mul_dvd_mul hpa hpa) (mul_dvd_mul hpb hpb)

/-- A representation $q = a^2 + b^2$ with $\gcd(a, q) = 1$ determines the root $i$ with
$b \equiv \pm i a \pmod q$ up to sign. -/
lemma eq_or_eq_sub_of_dvd {q a b i j : ℕ} (hco : a.Coprime q) (hi : i < q) (hj : j < q)
    (h₁ : (q : ℤ) ∣ b - i * a ∨ (q : ℤ) ∣ b + i * a)
    (h₂ : (q : ℤ) ∣ b - j * a ∨ (q : ℤ) ∣ b + j * a) : j = i ∨ j = q - i := by
  have hco' : IsCoprime (q : ℤ) (a : ℤ) := Nat.isCoprime_iff_coprime.2 hco.symm
  have key₁ : (q : ℤ) ∣ (j : ℤ) - i → j = i := fun h => by
    have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
    omega
  have key₂ : (q : ℤ) ∣ (j : ℤ) + i → j = i ∨ j = q - i := fun h => by
    have h' : q ∣ j + i := by exact_mod_cast h
    rcases Nat.eq_zero_or_pos (j + i) with h0 | h0
    · left
      omega
    · right
      have := Nat.eq_of_dvd_of_lt_two_mul h0.ne' h' (by omega)
      omega
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · refine Or.inl (key₁ (hco'.dvd_of_dvd_mul_right ?_))
    have := dvd_sub h₁ h₂
    convert this using 1
    ring
  · refine key₂ (hco'.dvd_of_dvd_mul_right ?_)
    have := dvd_sub h₂ h₁
    convert this using 1
    ring
  · refine key₂ (hco'.dvd_of_dvd_mul_right ?_)
    have := dvd_sub h₁ h₂
    convert this using 1
    ring
  · refine Or.inl (key₁ (hco'.dvd_of_dvd_mul_right ?_))
    have := dvd_sub h₂ h₁
    convert this using 1
    ring

/-- A squarefree $q > 1$ has at least half as many representations as a sum of two powerful
numbers as it has square roots of $-1$. -/
lemma card_sqrtNegOne_le_two_mul_sumRep {q : ℕ} (hq : Squarefree q) (hq1 : 1 < q) :
    #(sqrtNegOne q) ≤ 2 * sumRep {n | Powerful n} q := by
  classical
  have hex : ∀ i ∈ sqrtNegOne q, ∃ x : ℕ × ℕ, x.1 ^ 2 + x.2 ^ 2 = q ∧
      ((q : ℤ) ∣ x.2 - i * x.1 ∨ (q : ℤ) ∣ x.2 + i * x.1) := by
    intro i hi
    obtain ⟨a, b, h, h'⟩ :=
      exists_sq_add_sq_eq_of_dvd_sq_add_one hq hq1 (mem_sqrtNegOne.1 hi).2
    exact ⟨(a, b), h, h'⟩
  choose! g hg using hex
  have h₁ : #(sqrtNegOne q) ≤ 2 * #((sqrtNegOne q).image g) := by
    refine card_le_mul_card_image _ 2 fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    refine (card_le_card ?_).trans (card_le_two (a := i) (b := q - i))
    intro j hj
    obtain ⟨hj, hji⟩ := mem_filter.1 hj
    have hgi := hg i hi
    have hgj := hg j hj
    rw [hji] at hgj
    rcases eq_or_eq_sub_of_dvd (coprime_of_sq_add_sq_eq hq hgi.1) (mem_sqrtNegOne.1 hi).1
      (mem_sqrtNegOne.1 hj).1 hgi.2 hgj.2 with h | h
    · simp [h]
    · simp [h]
  have h₂ : #((sqrtNegOne q).image g) ≤ sumRep {n | Powerful n} q := by
    refine (card_le_card_of_injOn (fun x : ℕ × ℕ => (x.1 ^ 2, x.2 ^ 2)) ?_ ?_).trans_eq
      (sumRep_def _ q).symm
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hx)
      exact mem_coe.2 (mem_filter.2 ⟨HasAntidiagonal.mem_antidiagonal.2 (hg i hi).1,
        (powerful_iff_exists_sq_mul_cube _).2 ⟨_, 1, squarefree_one, by ring⟩,
        (powerful_iff_exists_sq_mul_cube _).2 ⟨_, 1, squarefree_one, by ring⟩⟩)
    · intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Nat.pow_left_injective two_ne_zero h.1)
        (Nat.pow_left_injective two_ne_zero h.2)
  omega

/-- A product $q$ of $k \ge 1$ distinct primes $p \equiv 1 \pmod 4$ satisfies
$2^k \le 2 r(q)$. -/
theorem two_pow_card_le_two_mul_sumRep {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 1)
    (hne : S.Nonempty) : 2 ^ #S ≤ 2 * sumRep {n | Powerful n} (∏ p ∈ S, p) := by
  have h1 : 1 < ∏ p ∈ S, p := by
    obtain ⟨p, hp⟩ := hne
    exact (hS p hp).1.one_lt.trans_le (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (prod_ne_zero_iff.2 fun r hr => (hS r hr).1.ne_zero))
      (dvd_prod_of_mem _ hp))
  exact (two_pow_card_le_card_sqrtNegOne S hS).trans
    (card_sqrtNegOne_le_two_mul_sumRep (squarefree_prod_of_prime S fun p hp => (hS p hp).1) h1)

lemma infinite_setOf_prime_one_mod_four : {n : ℕ | n.Prime ∧ n % 4 = 1}.Infinite := by
  refine (Nat.infinite_setOfPred_prime_and_eq_mod (q := 4) (a := 1) isUnit_one).mono
    fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn ⊢
  refine ⟨hn.1, ?_⟩
  have h := (ZMod.natCast_eq_natCast_iff' n 1 4).1 (by simpa using hn.2)
  omega

/-- The primes $p \equiv 1 \pmod 4$ in increasing order, counted from $k = 0$. -/
noncomputable def primeOneModFour (k : ℕ) : ℕ := Nat.nth (fun n => n.Prime ∧ n % 4 = 1) k

lemma primeOneModFour_spec (k : ℕ) :
    (primeOneModFour k).Prime ∧ primeOneModFour k % 4 = 1 :=
  Nat.nth_mem_of_infinite infinite_setOf_prime_one_mod_four k

lemma strictMono_primeOneModFour : StrictMono primeOneModFour :=
  Nat.nth_strictMono infinite_setOf_prime_one_mod_four

/-- The primes $p \equiv 1 \pmod 4$ are not sparse. For every $\eta > 0$, the $k$-th such
prime is at most $k^{1 + \eta}$ for infinitely many $k$. This follows from the divergence of
$\sum_{p \equiv 1 (4)} \log p / p$. -/
lemma frequently_primeOneModFour_le {η : ℝ} (hη : 0 < η) :
    ∃ᶠ k : ℕ in atTop, (primeOneModFour k : ℝ) ≤ (k : ℝ) ^ (1 + η) := by
  by_contra hne
  rw [not_frequently] at hne
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ =>
      (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 4) n else 0) / n :=
    ⟨_, rfl⟩
  have hf0 : ∀ n, 0 ≤ f n := by
    intro n
    rw [hf]
    refine div_nonneg ?_ (Nat.cast_nonneg n)
    split_ifs
    · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg _ n
    · exact le_rfl
  have hfle : ∀ n, f n ≤ Real.log n / n := by
    intro n
    rw [hf]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    split_ifs
    · exact (ArithmeticFunction.vonMangoldt.residueClass_le _ n).trans
        ArithmeticFunction.vonMangoldt_le_log
    · exact Real.log_natCast_nonneg n
  have hzero : ∀ n ∉ Set.range primeOneModFour, f n = 0 := by
    intro n hn
    have hn' : ¬ (n.Prime ∧ n % 4 = 1) := fun h => hn (by
      have e : Set.range primeOneModFour = {n : ℕ | n.Prime ∧ n % 4 = 1} :=
        Nat.range_nth_of_infinite infinite_setOf_prime_one_mod_four
      rw [e]
      exact h)
    rw [hf]
    by_cases hp : n.Prime
    · have h4 : n ∉ {m : ℕ | (m : ZMod 4) = 1} := fun h => hn' ⟨hp, by
        have h' := (ZMod.natCast_eq_natCast_iff' n 1 4).1 (by simpa using h)
        omega⟩
      simp only [ite_eq_left hp]
      rw [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_of_notMem h4, zero_div]
    · simp only [ite_eq_right hp, zero_div]
  have hsum : Summable (f ∘ primeOneModFour) := by
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = η / (2 * (1 + η)) := ⟨_, rfl⟩
    have hε0 : 0 < ε := by
      rw [hε]
      positivity
    have hε1 : ε ≤ 1 := by
      rw [hε, div_le_one (by positivity)]
      linarith
    have hexp : (1 + η) * (ε - 1) = -1 - η / 2 := by
      rw [hε]
      field_simp
      ring
    refine Summable.of_norm_bounded_eventually_nat
      ((Real.summable_nat_rpow.2 (by linarith : -1 - η / 2 < -1)).div_const ε) ?_
    filter_upwards [hne, eventually_ge_atTop 1] with k hk hk1
    have hp := primeOneModFour_spec k
    have hppos : (0 : ℝ) < primeOneModFour k := by exact_mod_cast hp.1.pos
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    rw [Function.comp_apply, Real.norm_of_nonneg (hf0 _)]
    calc f (primeOneModFour k) ≤ Real.log (primeOneModFour k) / primeOneModFour k := hfle _
      _ ≤ (primeOneModFour k : ℝ) ^ ε / ε / primeOneModFour k :=
          div_le_div_of_nonneg_right (Real.log_le_rpow_div hppos.le hε0) hppos.le
      _ = (primeOneModFour k : ℝ) ^ (ε - 1) / ε := by
          rw [Real.rpow_sub_one hppos.ne']
          ring
      _ ≤ ((k : ℝ) ^ (1 + η)) ^ (ε - 1) / ε :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity)
            (not_le.1 hk).le (by linarith)) hε0.le
      _ = (k : ℝ) ^ (-1 - η / 2) / ε := by rw [← Real.rpow_mul hkpos.le, hexp]
  refine ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div (q := 4) (a := 1)
    isUnit_one ?_
  have h := (strictMono_primeOneModFour.injective.summable_iff hzero).1 hsum
  rw [hf] at h
  exact h

/-- The product of the first $k$ primes $p \equiv 1 \pmod 4$. -/
noncomputable def primorialOneModFour (k : ℕ) : ℕ := ∏ j ∈ range k, primeOneModFour j

lemma two_pow_le_two_mul_sumRep_primorialOneModFour {k : ℕ} (hk : k ≠ 0) :
    2 ^ k ≤ 2 * sumRep {n | Powerful n} (primorialOneModFour k) := by
  classical
  have hinj : Set.InjOn primeOneModFour (range k : Set ℕ) :=
    strictMono_primeOneModFour.injective.injOn
  have h := two_pow_card_le_two_mul_sumRep (S := (range k).image primeOneModFour)
    (fun p hp => by
      obtain ⟨j, -, rfl⟩ := mem_image.1 hp
      exact primeOneModFour_spec j)
    ((nonempty_range_iff.2 hk).image _)
  rwa [Finset.card_image_of_injOn hinj, card_range, prod_image hinj] at h

lemma three_pow_le_primorialOneModFour (k : ℕ) : 3 ^ k ≤ primorialOneModFour k := by
  have h := pow_card_le_prod (range k) primeOneModFour 3 fun j _ => by
    have hp := primeOneModFour_spec j
    have := hp.1.two_le
    omega
  rwa [card_range] at h

lemma primorialOneModFour_le (k : ℕ) : primorialOneModFour k ≤ primeOneModFour k ^ k := by
  have h := prod_le_pow_card (range k) primeOneModFour (primeOneModFour k) fun j hj =>
    strictMono_primeOneModFour.monotone (mem_range.1 hj).le
  rwa [card_range] at h

/-- For every $\delta > 0$, infinitely many $n$ satisfy
$r(n) \ge n^{(\log 2 - \delta) / \log \log n}$. The $n$ are products of primes
$p \equiv 1 \pmod 4$. Each representation counted is a sum of two squares. -/
theorem frequently_rpow_log_two_div_log_log_le_sumRep {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((Real.log 2 - δ) / Real.log (Real.log n)) ≤ (sumRep {n | Powerful n} n : ℝ) := by
  have htend : Tendsto primorialOneModFour atTop atTop :=
    tendsto_atTop_mono (fun k => ((Nat.lt_pow_self (by norm_num : 1 < 3)).le.trans
      (three_pow_le_primorialOneModFour k))) tendsto_id
  refine htend.frequently ?_
  have hfreq := frequently_primeOneModFour_le (η := δ / 2) (by positivity)
  have hev : ∀ᶠ k : ℕ in atTop, 3 ≤ k ∧ 2 / δ ≤ (k : ℝ) :=
    (eventually_ge_atTop 3).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / δ))
  refine (hfreq.and_eventually hev).mono ?_
  rintro k ⟨hpk, hk3, hkδ⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = primorialOneModFour k := ⟨_, rfl⟩
  rw [← hn]
  have hK : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hK3 : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hn3 : (3 : ℝ) ^ k ≤ n := by
    rw [hn]
    exact_mod_cast three_pow_le_primorialOneModFour k
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn3
  have hL₁ : (k : ℝ) ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnpos, ← Real.exp_one_pow]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le k).trans hn3
  have hw : 1 ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le hK]
    exact Real.exp_one_lt_three.le.trans hK3
  have hppos : (0 : ℝ) < primeOneModFour k := by
    exact_mod_cast (primeOneModFour_spec k).1.pos
  have hL₂ : Real.log n ≤ (1 + δ / 2) * k * Real.log k := by
    have h1 : (n : ℝ) ≤ (primeOneModFour k : ℝ) ^ k := by
      rw [hn]
      exact_mod_cast primorialOneModFour_le k
    calc Real.log n ≤ Real.log ((primeOneModFour k : ℝ) ^ k) := Real.log_le_log hnpos h1
      _ = k * Real.log (primeOneModFour k) := Real.log_pow _ _
      _ ≤ k * Real.log ((k : ℝ) ^ (1 + δ / 2)) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hppos hpk) hK.le
      _ = (1 + δ / 2) * k * Real.log k := by
          rw [Real.log_rpow hK]
          ring
  have hz : Real.log k ≤ Real.log (Real.log n) := Real.log_le_log hK hL₁
  have hr : (2 : ℝ) ^ k ≤ 2 * (sumRep {n | Powerful n} n : ℝ) := by
    rw [hn]
    exact_mod_cast two_pow_le_two_mul_sumRep_primorialOneModFour (by omega : k ≠ 0)
  have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hmain : Real.log n * ((Real.log 2 - δ) / Real.log (Real.log n)) ≤
      Real.log 2 * ((k : ℝ) - 1) := by
    have hzpos : 0 < Real.log (Real.log n) := by linarith
    have hLpos : 0 ≤ Real.log n := by linarith
    rcases le_or_gt (Real.log 2 - δ) 0 with hc | hc
    · exact (mul_nonpos_of_nonneg_of_nonpos hLpos
        (div_nonpos_of_nonpos_of_nonneg hc hzpos.le)).trans
        (mul_nonneg hl0.le (by linarith))
    · have h2K : 2 ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).1 hkδ
      have hA : (1 + δ / 2) * (Real.log 2 - δ) ≤ Real.log 2 - δ / 2 := by
        nlinarith [mul_nonneg hδ.le (sub_nonneg.2 hl1), sq_nonneg δ]
      have hC : (1 + δ / 2) * (Real.log 2 - δ) * k ≤ Real.log 2 * ((k : ℝ) - 1) :=
        calc (1 + δ / 2) * (Real.log 2 - δ) * k ≤ (Real.log 2 - δ / 2) * k :=
              mul_le_mul_of_nonneg_right hA hK.le
          _ ≤ Real.log 2 * ((k : ℝ) - 1) := by linarith
      rw [← mul_div_assoc, div_le_iff₀ hzpos]
      calc Real.log n * (Real.log 2 - δ)
          ≤ (1 + δ / 2) * k * Real.log k * (Real.log 2 - δ) :=
            mul_le_mul_of_nonneg_right hL₂ hc.le
        _ ≤ (1 + δ / 2) * k * Real.log (Real.log n) * (Real.log 2 - δ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hz (by positivity)) hc.le
        _ = (1 + δ / 2) * (Real.log 2 - δ) * k * Real.log (Real.log n) := by ring
        _ ≤ Real.log 2 * ((k : ℝ) - 1) * Real.log (Real.log n) :=
            mul_le_mul_of_nonneg_right hC hzpos.le
  calc (n : ℝ) ^ ((Real.log 2 - δ) / Real.log (Real.log n))
      = Real.exp (Real.log n * ((Real.log 2 - δ) / Real.log (Real.log n))) :=
        Real.rpow_def_of_pos hnpos _
    _ ≤ Real.exp (Real.log 2 * ((k : ℝ) - 1)) := Real.exp_le_exp.2 hmain
    _ = (2 : ℝ) ^ ((k : ℝ) - 1) := (Real.rpow_def_of_pos two_pos _).symm
    _ = 2 ^ k / 2 := by rw [Real.rpow_sub_one two_ne_zero, Real.rpow_natCast]
    _ ≤ (sumRep {n | Powerful n} n : ℝ) := by linarith

/-- For every $\delta > 0$, infinitely many $n$ satisfy
$r(n) \ge n^{(\log 2 / 3 - \delta) / \log \log n}$. This is a weaker form of
`frequently_rpow_log_two_div_log_log_le_sumRep`. -/
theorem frequently_rpow_log_two_div_three_div_log_log_le_sumRep {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((Real.log 2 / 3 - δ) / Real.log (Real.log n)) ≤
        (sumRep {n | Powerful n} n : ℝ) := by
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (Real.log n) :=
    tendsto_log_log_natCast_atTop.eventually_ge_atTop 1
  refine ((frequently_rpow_log_two_div_log_log_le_sumRep hδ).and_eventually hev).mono ?_
  rintro n ⟨h, hz⟩
  obtain ⟨-, -, hn⟩ := exp_log_log_eq hz
  refine (Real.rpow_le_rpow_of_exponent_le ?_ ?_).trans h
  · exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h0 => by simp [h0] at hn
  · exact div_le_div_of_nonneg_right (by linarith [Real.log_pos one_lt_two]) (by linarith)

end Erdos943
