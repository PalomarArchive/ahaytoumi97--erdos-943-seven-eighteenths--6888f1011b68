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

public import Erdos943SevenEighteenths.LowerBound
public import Erdos943SevenEighteenths.Vojta
public import Erdos943SevenEighteenths.Wigert

/-!
# The solution of `Further943/Challenge.lean`

The definitions of the statements are in `Erdos943SevenEighteenths/FCDefs.lean` and
`Erdos943SevenEighteenths/VojtaDefs.lean`, with the same text as in the Challenge. The proofs are
in `Wigert.lean`, `Vojta.lean` and `LowerBound.lean`.
-/

@[expose] public section

open AdditiveCombinatorics Nat Filter Finset

/-- **Wigert's divisor bound.** For every $\delta > 0$, the number of divisors of $n$
satisfies $d(n) \le n^{(\log 2 + \delta) / \log \log n}$ for all large $n$. This is the theorem
of S. Wigert (1907). It has no hypothesis. -/
theorem Nat.card_divisors_le_rpow_div_log_log {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (#n.divisors : ℝ) ≤ (n : ℝ) ^ ((Real.log 2 + δ) / Real.log (Real.log n)) :=
  Erdos943.card_divisors_le_rpow_div_log_log hδ

namespace Erdos943

/-- **Erdős Problem 943 under the truncated Vojta inequality.** Let $A$ be the set of powerful
numbers and $1_A \ast 1_A(n)$ the number of ordered pairs $(a, b) \in A^2$ with $a + b = n$.
If `TruncatedVojta` holds, then $1_A \ast 1_A(n) \le n^{o(1)}$. The conclusion is the statement
of `Erdos943.erdos_943` in formal-conjectures, with the set written `{n | Powerful n}`. -/
theorem erdos_943.variants.of_truncatedVojta (h : TruncatedVojta) :
    ∃ (o : ℕ → ℝ), o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop, (sumRep {n | Powerful n} n) ≤ (n : ℝ)^(o n) :=
  erdos_943_of_truncatedVojta h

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
      (n : ℝ) ^ ((A + Real.log 5 / 2 + δ) / Real.log (Real.log n)) :=
  sumRep_le_rpow_div_log_log_of_truncatedVojtaWith hA h hC hb hδ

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
        (n : ℝ) ^ ((Real.log 5 / 2 + o n) / Real.log (Real.log n)) :=
  exists_isLittleO_sumRep_le_of_isSubexponential h hC hb

/-- **A lower bound without hypotheses.** For every $\delta > 0$, infinitely many $n$ satisfy
$$1_A \ast 1_A(n) \ge n^{(\log 2 - \delta) / \log \log n}.$$
So $1_A \ast 1_A(n) \le n^{o(1)}$ cannot be improved to $1_A \ast 1_A(n) \le n^{c / \log \log n}$
with $c < \log 2$. -/
theorem erdos_943.variants.frequently_lower_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((Real.log 2 - δ) / Real.log (Real.log n)) ≤ (sumRep {n | Powerful n} n : ℝ) :=
  frequently_rpow_log_two_div_log_log_le_sumRep hδ

end Erdos943
