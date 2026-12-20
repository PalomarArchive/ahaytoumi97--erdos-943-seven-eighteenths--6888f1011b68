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
# The truncated Vojta inequality: definitions

The definitions `Erdos943.contactRad`, `Erdos943.TruncatedVojta` and
`Erdos943.TruncatedVojtaWith`, with the same text and the same imports as in
`Further943/Challenge.lean`, so that both modules elaborate them to the same constants.
`Erdos943SevenEighteenths/Vojta.lean` uses them.
-/

@[expose] public section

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
