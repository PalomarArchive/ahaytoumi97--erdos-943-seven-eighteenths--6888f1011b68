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

public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Erdős Problem 943: a conditional proof, Wigert's divisor bound and a lower bound

*References:*
- [Er76] P. Erdős, *Problems and results on number theoretic properties of consecutive integers
  and related questions*. Proc. Fifth Manitoba Conf. Numer. Math. (1975), 1976, 25–44.
- [EP943] T. F. Bloom, [Erdős Problem #943](https://www.erdosproblems.com/943).
- [Vo98] P. Vojta, *A more general abc conjecture*. Internat. Math. Res. Notices 1998, no. 21,
  1103–1116. [arXiv:math/9806171](https://arxiv.org/abs/math/9806171).
- [Hx] *Sums of two powerful numbers and canonical heights of rational maps*. Preprint
  [hexagon:2612.01710v1](https://hexagonmath.org/abs/2612.01710), 13 December 2026, deposited
  under the pseudonym JustARandomGuy. The deposit is labelled "Primarily AI-generated text" and
  "Human understanding: no parts".
- [Wi07] S. Wigert, *Sur l'ordre de grandeur du nombre des diviseurs d'un entier*. Ark. Mat.
  Astron. Fys. 3 (1907), no. 18.

Let $A$ be the set of powerful numbers (`Nat.Powerful`, which holds for $0$) and let
$r(n) = 1_A \ast 1_A(n)$ (`sumRep {n | Powerful n} n`) be the number of ordered pairs
$(a, b) \in A^2$ with $a + b = n$. Erdős Problem 943 asks whether $r(n) = n^{o(1)}$. It is open.
None of the theorems below proves it.

The definitions `Set.indicatorOne`, `AdditiveCombinatorics.sumConv`,
`AdditiveCombinatorics.sumRep`, `Nat.Full` and `Nat.Powerful` are verbatim copies from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at
commit `fc4acdfc6e94637dcd55e7067329bef24859ec82`. They are the same as in the root
`Challenge.lean` of this repository. `Nat.Powerful 0` holds, so $r(n)$ counts $(0, n)$ and
$(n, 0)$ when $n$ is powerful. This changes $r(n)$ by at most $2$ and does not affect the
theorems.

The theorems:

1. `Nat.card_divisors_le_rpow_div_log_log`: Wigert's bound [Wi07]. For every $\delta > 0$,
   $d(n) \le n^{(\log 2 + \delta) / \log \log n}$ for all large $n$. No hypothesis.
2. `Erdos943.erdos_943.variants.of_truncatedVojta`: if the truncated Vojta inequality
   `TruncatedVojta` holds, then $r(n) \le n^{o(1)}$. The conclusion is the statement of
   `Erdos943.erdos_943` in formal-conjectures. This is Theorem A of [Hx], whose proof the Lean
   proof adapts.
3. `Erdos943.erdos_943.variants.rate_of_truncatedVojtaWith`: under a quantitative form
   `TruncatedVojtaWith C b` with $C(\ell) \le e^{A \ell}$ and $\log b(\ell) \le e^{A \ell}$ for
   large $\ell$, where $A > 0$ is fixed,
   $r(n) \le n^{(A + \tfrac12 \log 5 + \delta) / \log \log n}$ for every $\delta > 0$ and all
   large $n$. [Hx] gives no rate. The growth condition on $C$ and $b$ is our own assumption. It
   is not part of Vojta's conjecture, and we know no evidence for or against it.
4. `Erdos943.erdos_943.variants.rate_of_isSubexponential`: if $C$ and
   $\ell \mapsto \log b(\ell)$ meet that bound for *every* $A > 0$ (`IsSubexponential`), the
   term $A$ disappears: $r(n) \le n^{(\tfrac12 \log 5 + o(1)) / \log \log n}$.
5. `Erdos943.erdos_943.variants.frequently_lower_bound`: for every $\delta > 0$, infinitely many
   $n$ satisfy $r(n) \ge n^{(\log 2 - \delta) / \log \log n}$. No hypothesis. So the conjectured
   bound $r(n) \le n^{o(1)}$ cannot be sharpened to $r(n) \le n^{c / \log \log n}$ with
   $c < \log 2$. We know no source for this bound. Its novelty is unknown.

**The hypothesis.** `TruncatedVojta` is a special case of Conjecture 2.3 of [Vo98]: the variety
$(\mathbb{P}^1)^k$ over $\mathbb{Q}$ with $S = \{\infty\}$, the normal crossings divisor of the
$3k$ hyperplanes $t_j \in \{0, 1, \infty\}$, $A = \mathcal{O}(1, \dots, 1)$, and rational points
in $(0, 1)^k$. Vojta defines the truncated counting function with
$\min\{1, n_v\}$, where $n_v$ is the multiplicity of the prime in the pullback of the whole
divisor. So each prime counts once, even where several coordinates meet the divisor. This gives
the radical `contactRad`. For $k = 1$ the inequality is the abc conjecture. The docstring of
`TruncatedVojta` gives the translation. [Hx] states the same inequality as its (2.1) and credits
the translation to an OpenAI preprint, *Vojta's conjecture and strong Bombieri–Lang*
(11 December 2026), which we have not read.

**The proofs** are in `Erdos943SevenEighteenths/Wigert.lean`, `Vojta.lean` and
`LowerBound.lean`. Their module docstrings sketch them. Wigert's bound uses the explicit
estimate $d(n) \le n^s (1 + 2 \log n)^{\lceil 2^{1/s} \rceil}$. The conditional proof applies
the inequality to $k = 8 \ell$ representations of the same $n$ at once, so that the primes of
$n$ count only once, and bounds the exceptional set by the degree of $P$ in each variable. The
lower bound takes $n$ to be a product of $k$ primes $p \equiv 1 \pmod 4$, counts its
representations as a sum of two squares by Thue's lemma, and uses the infinitude of primes
$p \equiv 1 \pmod 4$ in the strong form of Dirichlet's theorem in Mathlib.

**Provenance.** Adam Haytoumi directed the work. AI agents (Claude, by Anthropic, in Claude
Code) wrote the Lean code and the proofs of theorems 1, 3, 4 and 5, and adapted the proof of [Hx]
for theorem 2. No human has independently reviewed the mathematics.
-/

@[expose] public section

namespace Set

variable {α R : Type*} [One R] [Zero R] (A : Set α)

/-- A polymorphic indicator function `𝟙_A` which is `1` on `A` and `0` outside. -/
noncomputable def indicatorOne : α → R := indicator A (fun _ ↦ 1)

scoped notation "𝟙_" A:max => indicatorOne A

end Set

namespace AdditiveCombinatorics

open Finset Set

variable {R : Type*} [Semiring R]

/-- The sum convolution of two functions `f, g : ℕ → R`, also known as the Cauchy product.
`(f ∗ g) n = ∑_{a+b=n} f(a)g(b)`. -/
def sumConv (f g : ℕ → R) (n : ℕ) : R := ∑ p ∈ antidiagonal n, f p.1 * g p.2

infixl:70 " ∗ " => sumConv

/-- The number of sum representations is the sum convolution of `A`'s indicator
function with itself: $1_A\ast 1_A(n)$. -/
noncomputable def sumRep (A : Set ℕ) : ℕ → ℕ := (𝟙_A ∗ 𝟙_A)

end AdditiveCombinatorics

namespace Nat

/--
A natural number $n$ is said to be $k$-full (or $k$-powerful) if for every prime factor $p$ of $n$,
the $k$-th power $p^k$ also divides $n$.
-/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

/--
A [Powerful number](https://en.wikipedia.org/wiki/Powerful_number) is a natural number $n$ where
for every prime divisor $p$, $p^2$ divides $n$.
Powerful numbers are also known as "squareful", "square-full", or "$2$-full".
-/
abbrev Powerful : ℕ → Prop := (2).Full

end Nat

namespace Erdos943

open Filter

/-- For $t = (t_1, \dots, t_k) \in \mathbb{Q}^k$, write $t_j = x_j / m_j$ in lowest terms with
$m_j > 0$. This is the product of the distinct primes that divide
$\prod_j |x_j| (m_j - |x_j|) m_j$, as a real number. For $t \in (0, 1)^k$ these are the primes
at which some $t_j$ reduces to $0$, $1$ or $\infty$, and each of them counts once. The
definition is used only for $t \in (0, 1)^k$. -/
noncomputable def contactRad {k : ℕ} (t : Fin k → ℚ) : ℝ :=
  ∏ p ∈ (∏ j, (t j).num.natAbs * ((t j).den - (t j).num.natAbs) * (t j).den).primeFactors,
    (p : ℝ)

/-- **The truncated Vojta inequality** for the rational points of $(\mathbb{P}^1)^k$ in
$(0, 1)^k$, with the divisor $D$ formed by the $3k$ hyperplanes $t_j = 0$, $t_j = 1$ and
$t_j = \infty$. For all $k$ and $\eta > 0$ there are a constant $C$ and a nonzero polynomial
$P \in \mathbb{Q}[t_1, \dots, t_k]$ such that
$$(1 - \eta) \sum_j \log m_j \le \log \operatorname{rad}\Big(\prod_j x_j (m_j - x_j) m_j\Big) + C$$
for every $t \in (0, 1)^k$ with $P(t) \ne 0$, where $t_j = x_j / m_j$ in lowest terms
(`contactRad`). Here $\log m_j$ is the height of $t_j$.

This is a special case of Conjecture 2.3 of P. Vojta, *A more general abc conjecture*, Internat.
Math. Res. Notices 1998, no. 21, 1103–1116: take the base field $\mathbb{Q}$, $S = \{\infty\}$,
$X = (\mathbb{P}^1)^k$, the normal crossings divisor $D$ above, $A = \mathcal{O}(1, \dots, 1)$
and degree $r = 1$. Then $K_X + D = \mathcal{O}(1, \dots, 1)$, so
$h_{K(D)}(t) = h_A(t) = \sum_j \log m_j + O(1)$. Vojta's truncated counting function
$N^{(1)}(D, t)$ counts each prime once, so it equals the logarithm of `contactRad t`.
Vojta's exceptional set is a proper Zariski-closed subset of $X$, and its trace on the affine
chart lies in the zero set of a nonzero polynomial. For $k = 1$ the inequality is the abc
conjecture for $x + (m - x) = m$. The conjecture is open. This is a hypothesis, not a theorem.
-/
def TruncatedVojta : Prop :=
  ∀ k : ℕ, ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∃ P : MvPolynomial (Fin k) ℚ, P ≠ 0 ∧
    ∀ t : Fin k → ℚ, (∀ j, 0 < t j ∧ t j < 1) → MvPolynomial.eval t P ≠ 0 →
      (1 - η) * ∑ j, Real.log (t j).den ≤ Real.log (contactRad t) + C

/-- A quantitative form of `TruncatedVojta` for the parameters of this development:
$k = 8 \ell$ and $\eta = 1 / (4 \ell)$ for $\ell \ge 1$, with the constant $C(\ell)$ and an
exceptional polynomial whose degree in each variable is at most $b(\ell)$. For each $\ell$,
`TruncatedVojta` gives such a $C(\ell)$ and $b(\ell)$. The theorems that use this hypothesis also
assume a growth condition on both, namely that $C(\ell)$ and $\log b(\ell)$ stay below
$e^{A \ell}$ for large $\ell$: for one fixed $A > 0$ in
`erdos_943.variants.rate_of_truncatedVojtaWith`, and for every $A > 0$ in
`erdos_943.variants.rate_of_isSubexponential`. That condition is our own: it is not part of
Vojta's conjecture.

It is a condition on the pair, and a bound on $C$ alone says nothing, because $C$ and $b$ trade
against each other. Assume `TruncatedVojta` and apply it at $\eta = 1 / (8 \ell)$ in place of
$1 / (4 \ell)$, with constant $C'$. The spare $(1 / (8 \ell)) \sum_j \log m_j$ absorbs $C'$ once
$\sum_j \log m_j \ge 8 \ell C'$; below that threshold every $m_j \le e^{8 \ell C'}$, so finitely
many $t$ remain, and multiplying the exceptional polynomial by $\prod_v (t_1 - v)$ over their
distinct first coordinates removes those too. So $C$ may always be taken to be $0$. The price is
in the degree: if the polynomial of that application has degree at most $b'(\ell)$ in each
variable and $M$ distinct first coordinates are removed, the new bound is $b'(\ell) + M$, with
$M \le e^{16 \ell C'(\ell)}$. `TruncatedVojta` bounds no degree, so $b'(\ell)$ itself is not
controlled. This is a hypothesis, not a theorem. -/
def TruncatedVojtaWith (C : ℕ → ℝ) (b : ℕ → ℕ) : Prop :=
  ∀ ℓ : ℕ, 0 < ℓ → ∃ P : MvPolynomial (Fin (8 * ℓ)) ℚ, P ≠ 0 ∧ (∀ j, P.degreeOf j ≤ b ℓ) ∧
    ∀ t : Fin (8 * ℓ) → ℚ, (∀ j, 0 < t j ∧ t j < 1) → MvPolynomial.eval t P ≠ 0 →
      (1 - 1 / (4 * (ℓ : ℝ))) * ∑ j, Real.log (t j).den ≤ Real.log (contactRad t) + C ℓ

/-- A function grows subexponentially: for every $A > 0$ it is below
$e^{A \ell}$ for all large $\ell$. Equivalently $\log^+ f(\ell) = o(\ell)$. A bound
$f(\ell) \le c \ell^d$ gives this, so any constant polynomial in the number of marks is
subexponential. -/
def IsSubexponential (f : ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ᶠ ℓ : ℕ in atTop, f ℓ ≤ Real.exp (A * ℓ)

end Erdos943

open AdditiveCombinatorics Nat Filter Finset

/-- **Wigert's divisor bound.** For every $\delta > 0$, the number of divisors of $n$
satisfies $d(n) \le n^{(\log 2 + \delta) / \log \log n}$ for all large $n$. This is the theorem
of S. Wigert (1907). It has no hypothesis. -/
theorem Nat.card_divisors_le_rpow_div_log_log {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (#n.divisors : ℝ) ≤ (n : ℝ) ^ ((Real.log 2 + δ) / Real.log (Real.log n)) := by
  sorry

namespace Erdos943

/-- **Erdős Problem 943 under the truncated Vojta inequality.** Let $A$ be the set of powerful
numbers and $1_A \ast 1_A(n)$ the number of ordered pairs $(a, b) \in A^2$ with $a + b = n$.
If `TruncatedVojta` holds, then $1_A \ast 1_A(n) \le n^{o(1)}$. The conclusion is the statement
of `Erdos943.erdos_943` in formal-conjectures, with the set written `{n | Powerful n}`. -/
theorem erdos_943.variants.of_truncatedVojta (h : TruncatedVojta) :
    ∃ (o : ℕ → ℝ), o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop, (sumRep {n | Powerful n} n) ≤ (n : ℝ)^(o n) := by
  sorry

/-- **A rate under a quantitative truncated Vojta inequality.** Assume
`TruncatedVojtaWith C b` with $C(\ell) \le e^{A \ell}$ and $\log b(\ell) \le e^{A \ell}$ for all
large $\ell$, where $A > 0$. Then for every $\delta > 0$ and all large $n$,
$$1_A \ast 1_A(n) \le n^{(A + \tfrac12 \log 5 + \delta) / \log \log n}.$$
The growth condition on $C$ and $b$ is our own assumption, not part of Vojta's conjecture. -/
theorem erdos_943.variants.rate_of_truncatedVojtaWith {C : ℕ → ℝ} {b : ℕ → ℕ} {A : ℝ}
    (hA : 0 < A) (h : TruncatedVojtaWith C b)
    (hC : ∀ᶠ ℓ : ℕ in atTop, C ℓ ≤ Real.exp (A * ℓ))
    (hb : ∀ᶠ ℓ : ℕ in atTop, Real.log (b ℓ) ≤ Real.exp (A * ℓ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (sumRep {n | Powerful n} n : ℝ) ≤
      (n : ℝ) ^ ((A + Real.log 5 / 2 + δ) / Real.log (Real.log n)) := by
  sorry

/-- **The rate with no leftover constant.** Assume `TruncatedVojtaWith C b` where $C$ and
$\ell \mapsto \log b(\ell)$ are both `IsSubexponential`. Then
$$1_A \ast 1_A(n) \le n^{(\tfrac12 \log 5 + o(1)) / \log \log n}.$$
The $A$ of `rate_of_truncatedVojtaWith` is not a cost of the method. There $A$ is a fixed input,
and the proof takes $\ell = \lceil \log \log n / (A + \delta / 5) \rceil$. Here, for each target
$\delta > 0$, that theorem is applied with $A = \delta / 2$, which `IsSubexponential` supplies,
and with $\delta / 2$ for the remaining error. Then
$\delta / 2 + \tfrac12 \log 5 + \delta / 2$ gives the exponent $\tfrac12 \log 5 + \delta$, and
letting $\delta$ tend to $0$ gives the $o(1)$ form. -/
theorem erdos_943.variants.rate_of_isSubexponential {C : ℕ → ℝ} {b : ℕ → ℕ}
    (h : TruncatedVojtaWith C b) (hC : IsSubexponential C)
    (hb : IsSubexponential fun ℓ => Real.log (b ℓ)) :
    ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop,
      (sumRep {n | Powerful n} n : ℝ) ≤
        (n : ℝ) ^ ((Real.log 5 / 2 + o n) / Real.log (Real.log n)) := by
  sorry

/-- **A lower bound without hypotheses.** For every $\delta > 0$, infinitely many $n$ satisfy
$$1_A \ast 1_A(n) \ge n^{(\log 2 - \delta) / \log \log n}.$$
So $1_A \ast 1_A(n) \le n^{o(1)}$ cannot be improved to $1_A \ast 1_A(n) \le n^{c / \log \log n}$
with $c < \log 2$. -/
theorem erdos_943.variants.frequently_lower_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((Real.log 2 - δ) / Real.log (Real.log n)) ≤ (sumRep {n | Powerful n} n : ℝ) := by
  sorry

end Erdos943
