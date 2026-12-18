# Erdős Problem 943: the bound $r(n) \ll n^{7/18 + \varepsilon}$ in Lean 4

This repository proves an unconditional upper bound for the number of ways to write $n$ as a
sum of two powerful numbers. It also proves three related results: the conjecture under the
truncated Vojta inequality, Wigert's divisor bound, and an unconditional lower bound. See
[Further results](#further-results). The proofs have no `sorry` and no new axiom. The only
unproved assumptions are the Vojta hypotheses, and the conditional theorems take them as explicit
arguments. The repository builds with Lean v4.36.0 and Mathlib v4.36.0 without errors or
warnings.

> **Erdős Problem 943 remains open.** This repository proves a weaker bound, and the conjecture
> only under an open hypothesis. It does not prove the conjecture $r(n) = n^{o(1)}$. See
> [Status](#status).

## The theorem

A natural number $a$ is *powerful* if $p^2 \mid a$ for every prime $p \mid a$. Let $A$ be the
set of powerful numbers. Then $r(n) = 1_A \ast 1_A(n)$ is the number of ordered pairs
$(a, b) \in A^2$ with $a + b = n$.

**Theorem.** For every $\varepsilon > 0$ there is $C > 0$ such that
$r(n) \le C n^{7/18 + \varepsilon}$ for all $n \ge 1$.

`Challenge.lean` states the theorem as a big-O bound:

```lean
theorem erdos_943.variants.upper_bound_seven_eighteenths :
    ∀ ε > (0 : ℝ), (fun n : ℕ ↦ (sumRep {n | Powerful n} n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((7 : ℝ) / 18 + ε)
```

The definitions `Nat.Full`, `Nat.Powerful`, `Set.indicatorOne`, `AdditiveCombinatorics.sumConv`
and `AdditiveCombinatorics.sumRep` are verbatim copies from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at
commit `fc4acdfc6e94637dcd55e7067329bef24859ec82`. The theorem has the name and the statement of
a variant proposed for its file `FormalConjectures/ErdosProblems/943.lean`. In Mathlib v4.36.0
`Set` is a structure, not a predicate, so the statement writes the set as `{n | Powerful n}`.

Notes:

- The trivial bound is $r(n) \ll n^{1/2}$, because there are $\ll n^{1/2}$ powerful numbers up
  to $n$. The exponent $7/18 \approx 0.389$ is smaller.
- `Nat.Powerful 0` holds. So $r(n)$ counts $(0, n)$ and $(n, 0)$ when $n$ is powerful. This
  changes $r(n)$ by at most $2$. It also gives $r(0) = 1$, so the bound with a constant needs
  $n \ge 1$.
- The constant $C$ depends on $\varepsilon$. The proof does not compute it.
- The proof is elementary. It uses divisor bounds, a hyperbola split and finite Fourier
  analysis. It uses no Weil bound.

## Further results

The root `Challenge.lean` and `Solution.lean` state only the $7/18$ bound. A second Challenge,
`Further943/Challenge.lean`, states the five results below for a separate Palomar entry. Its
module docstring explains each statement, the hypotheses and the sources. Unless a name says
otherwise, the library names below are in the namespace `Erdos943`.

**The conjecture under the truncated Vojta inequality** (`Vojta.lean`). The hypothesis
`TruncatedVojta` is the truncated Vojta inequality for $(\mathbb{P}^1)^k$ marked at
$0, 1, \infty$, for rational points in $(0, 1)^k$, with a nonzero polynomial as exceptional
set. It is a special case of Conjecture 2.3 of Vojta, *A more general abc conjecture* (IMRN
1998). Vojta's truncated counting function counts each prime once, which gives the radical in
`contactRad`. The conjecture is open. Under it, the statement of `erdos_943` holds:

```lean
theorem erdos_943_of_truncatedVojta (h : TruncatedVojta) :
    ∃ (o : ℕ → ℝ), o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop, (sumRep {n | Powerful n} n) ≤ (n : ℝ)^(o n)
```

The argument follows the proof of Theorem A of the preprint
[hexagon:2612.01710](https://hexagonmath.org/pdf/2612.01710v1), which is labelled as primarily
AI-generated. With a rate in the hypothesis (`TruncatedVojtaWith C b`, with
$C(\ell) \le e^{A \ell}$ and $\log b(\ell) \le e^{A \ell}$ for all large $\ell$),
`sumRep_le_rpow_div_log_log_of_truncatedVojtaWith` gives
$r(n) \le n^{(A + \tfrac12 \log 5 + \delta) / \log \log n}$ for every $\delta > 0$ and all large
$n$. The term $A$ disappears when $C$ and $\ell \mapsto \log b(\ell)$ grow subexponentially,
which any bound polynomial in $\ell$ gives:
`exists_isLittleO_sumRep_le_of_isSubexponential` then gives
$r(n) \le n^{(\tfrac12 \log 5 + o(1)) / \log \log n}$.
This growth condition is our own. It is not in Vojta's conjecture or in the preprint.

**Wigert's divisor bound** (`Wigert.lean`). For every $\delta > 0$,
$d(n) \le n^{(\log 2 + \delta) / \log \log n}$ for all large $n$, without hypotheses:

```lean
theorem card_divisors_le_rpow_div_log_log {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (#n.divisors : ℝ) ≤ (n : ℝ) ^ ((Real.log 2 + δ) / Real.log (Real.log n))
```

**A lower bound** (`LowerBound.lean`). For every $\delta > 0$, infinitely many $n$ satisfy
$r(n) \ge n^{(\log 2 - \delta) / \log \log n}$, without hypotheses:

```lean
theorem frequently_rpow_log_two_div_log_log_le_sumRep {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((Real.log 2 - δ) / Real.log (Real.log n)) ≤ (sumRep {n | Powerful n} n : ℝ)
```

The proof takes $n$ to be a product of $k$ primes $p \equiv 1 \pmod 4$. Such an $n$ has at
least $2^{k-1}$ representations as a sum of two squares, by Thue's lemma. So the conjecture
$r(n) \le n^{o(1)}$ cannot be improved to $r(n) \le n^{c / \log \log n}$ with $c < \log 2$.

## Layout

The layout follows the [Palomar](https://palomar-registry.org/) registry: a Challenge with the
statements, a Solution that proves them, a Comparator configuration and metadata. The repository
has two such sets, one for each Palomar entry. The root files are for the $7/18$ bound. The
files in `Further943/` are for the results of [Further results](#further-results).

| File | Content |
| --- | --- |
| `Challenge.lean` | The definitions and the statement, with `sorry`. It imports only Mathlib. |
| `Solution.lean` | The same statement, proved by the theorems of `Proof.lean`. |
| `Erdos943SevenEighteenths/FCDefs.lean` | The definitions of `Challenge.lean`, with the same imports. |
| `Erdos943SevenEighteenths/FCLemmas.lean` | `AdditiveCombinatorics.sumRep_def`, copied from formal-conjectures. |
| `Erdos943SevenEighteenths/Proof.lean` | The proof. |
| `Erdos943SevenEighteenths/Wigert.lean` | Wigert's divisor bound. |
| `Erdos943SevenEighteenths/Vojta.lean` | The conjecture under the truncated Vojta inequality. |
| `Erdos943SevenEighteenths/LowerBound.lean` | The lower bound from sums of two squares. |
| `Erdos943SevenEighteenths/VojtaDefs.lean` | The definitions of the Vojta hypotheses, with the same text and imports as in `Further943/Challenge.lean`. |
| `comparator.json` | The theorem to compare and the permitted axioms. |
| `formalization.yaml` | Metadata: authors, sources, AI use and review status. |
| `Further943/Challenge.lean` | The five further results, with `sorry`. It imports only Mathlib. |
| `Further943/Solution.lean` | The same statements, proved by `Wigert.lean`, `Vojta.lean` and `LowerBound.lean`. |
| `Further943/comparator.json` | The five theorems to compare and the permitted axioms. |
| `Further943/formalization.yaml` | Metadata of the second entry. |
| `.github/workflows/palomar-preflight.yml` | Runs Palomar's submission checks on GitHub. It starts only by hand. |

## Status

Erdős Problem 943 ([erdosproblems.com/943](https://www.erdosproblems.com/943)) asks whether
$r(n) = n^{o(1)}$. It remains open. formal-conjectures states it as `Erdos943.erdos_943`, with
category `research open`. The bound $n^{7/18 + \varepsilon}$ is a fixed power of $n$, far from
$n^{o(1)}$.

Przemek Chojecki posted the bound $r(n) \ll n^{2/5 + \varepsilon}$ on the
[forum thread of the problem](https://www.erdosproblems.com/forum/thread/943) on 18 March 2026.
The exponent $7/18 < 2/5$ improves it. We have not made a full literature search.

The conditional theorems do not change the status: the truncated Vojta inequality is open. The
lower bound shows that $r(n)$ is not bounded, but it is consistent with $r(n) = n^{o(1)}$.

## Proof architecture

**Reduction to active pairs.** Every powerful $a \ge 1$ is uniquely $x^2 y^3$ with $y$
squarefree. So $r(n)$ is at most $2$ plus the number of solutions of
$x_1^2 y_1^3 + x_2^2 y_2^3 = n$ with $x_i \ge 1$ and $y_i$ squarefree. For fixed $(y_1, y_2)$
this is a positive definite binary quadratic equation. A divisor bound in
$\mathbb{Z}[\sqrt{-y_1^3 y_2^3}]$ gives $\ll_\varepsilon n^{\varepsilon}$ solutions. So it
suffices to count the *active pairs*: the pairs $(y_1, y_2)$ with at least one solution.

Four steps bound the number of active pairs. Let $B_0 = n^{1/6}$, $B = n^{2/9}$ and
$X = n^{1/4}$.

1. **Hyperbola split.** An active pair with $y_1 > B$ is determined by $(x_1, y_1)$, because
   $y_2$ is the squarefree cube part of $n - x_1^2 y_1^3$. Counted row by row, there are at
   most $2 \sqrt{n / B}$ points $(x, y)$ with $y > B$ and $x^2 y^3 \le n$. So at most
   $2 B_0 B + 4 \sqrt{n / B} \le 8 n^{7/18}$ active pairs lie outside the box
   $B_0 < y_1, y_2 \le B$.
2. **Primitive divisor reduction.** A pair is active for $n$ iff it is $(g y_1', g y_2')$ for
   some $d > 0$, some $g$ and some *primitive* pair $(y_1', y_2')$ of $n / (d^2 g^3)$, where
   $d^2 g^3 \mid n$ and $g$ is squarefree and coprime to $y_1' y_2'$. Primitive means that
   $\gcd(y_1', y_2') = 1$ and that some solution has $\gcd(x_1', x_2') = 1$. The count uses
   only the forward direction. For a solution $(x_1, x_2)$ of an active pair, take
   $g = \gcd(y_1, y_2)$ and $d = \gcd(x_1, x_2)$. Then $(y_1 / g, y_2 / g)$ is a primitive pair
   of $n / (d^2 g^3)$, with the solution $(x_1 / d, x_2 / d)$. Since $d$ and $g$ divide $n$,
   there are at most $d(n)^2 = n^{o(1)}$ choices of $(d, g)$. So it suffices to count
   primitive pairs.
3. **Product trick.** A primitive pair in the box with $y_1 \le y_2 = c$ gives a primitive
   solution with $y_1 \le c$. Let $F$ be the number of these solutions on the surface
   $y_2 = c$. Since $y_1, y_2 > B_0$, they have $x_1, x_2 \le X$. They satisfy
   $x_1^2 y_1^3 \equiv n \pmod{c^3}$. Let $g = \gcd(c, n)$ and $m = c / \gcd(c, 30 n)$. Then
   $m$ is squarefree and coprime to $30$, $n$ and $g$. Also $c \le 30 g m$, because
   $\gcd(c, 30 n) \le 30 g$. Since $c$ is squarefree and coprime to $y_1$, the congruence gives
   $g = \gcd(c, x_1)$, so $g$ divides $x_1$. The map $(x_1, y_1) \mapsto (x_1 / g, y_1)$ sends
   each solution to a solution of $x^2 y^3 \equiv a \pmod{m^3}$ in the box
   $[1, \lfloor X / g \rfloor] \times [1, c]$, where $a = n g^{-2}$ is a unit. The map is
   injective, because $x_1$ and $y_1$ determine $x_2$. This box is too small to complete the
   sum. But if $(x, y)$ and $(x', y')$ are solutions, then $(x x', y y')$ is a solution of
   $u^2 v^3 \equiv a^2 \pmod{m^3}$ in the squared box
   $[1, \lfloor X / g \rfloor^2] \times [1, c^2]$. So $F^2$ is at most a divisor bound times
   the count in the squared box. Since $c^2 \ge m^2$, Step 4 with $m$ in place of $c$ bounds
   that count by $\ll d(m) (\lfloor X / g \rfloor^2 c^2 / m^3 + c^2 / m^{1/2})$. Since
   $c \le 30 g m$, the first term is at most $900 X^2 / m$. So
   $F^2 \ll n^{\varepsilon} (X^2 / m + c^2 / m^{1/2})$.
4. **Finite Fourier completion on `ZMod (c ^ 3)`.** Let $c$ be squarefree and coprime to $30$,
   and let $a$ be a unit modulo $c^3$. The box $[1, Y_1] \times [1, Y_2]$ contains at most
   $4 c^{3/2} \sum_{e \mid c} e^{-3/2} (2 Y_1 e / c^3 + 1)(2 Y_2 e / c^2 + 1)$ solutions of
   $x^2 y^3 \equiv a \pmod{c^3}$. This is
   $\ll d(c) (Y_1 Y_2 / c^3 + Y_1 / c^{3/2} + Y_2 / c^{1/2} + c^{3/2})$. The solutions
   modulo $c^3$ are the pairs $(u, v) = (t^3 a^{-1}, a t^{-2})$ for the units $t$. The proof
   majorizes the box by Fejér kernels on $[0, 2 Y_1)$ and $[0, 2 Y_2)$, expands them in
   additive characters $\psi$ and averages over $t \mapsto t (1 + c s)$. Since $c^3 = 0$ in
   `ZMod (c ^ 3)`, the phase is quadratic in $s$. This bounds $c^9 Y_1 Y_2$ times the count by
   the sum, over the units $t$ and the frequencies $(h, k)$, of $W_1(h) W_2(k) |G|$. Here
   $W_i(h) = |\sum_{0 \le j < 2 Y_i} \psi(h j)|^2 \ge 0$ are the Fejér weights, and $G$ is a
   Gauss sum in $s$.

   Let $e = \gcd(h u + k v, c)$. Differencing gives $|G| \le (c^5 e)^{1/2}$. The quadratic
   coefficient $-3 c^2 (h u + k v)$ of the phase vanishes when multiplied by $c / e$. So
   shifting $s$ by multiples of $c / e$ shows that $G = 0$ unless $c e \mid 3 h u - 2 k v$.
   Then $e$ divides $2 (h u + k v) + (3 h u - 2 k v) = 5 h u$. Since $5 u$ is a unit,
   $e \mid h$. The weights $W_1(h)$ over the multiples $h$ of $e$ sum to at most
   $2 Y_1 (2 Y_1 + c^3 / e)$. For each such $h$, the $k$ with $c e \mid 3 h u - 2 k v$ form one
   class modulo $c e$, because $2 v$ is a unit. Their weights $W_2(k)$ sum to at most
   $2 Y_2 (2 Y_2 + c^2 / e)$. So each $t$ contributes at most
   $\sum_{e \mid c} (c^5 e)^{1/2} \cdot 2 Y_1 (2 Y_1 + c^3 / e) \cdot 2 Y_2 (2 Y_2 + c^2 / e)$.
   Summing over the at most $c^3$ units $t$ and dividing by $c^9 Y_1 Y_2$ gives the bound
   above. The two weighted sums give its factors $2 Y_1 e / c^3 + 1$ and $2 Y_2 e / c^2 + 1$.

**Assembly.** By Steps 3 and 4, the surface $y_2 = c$ carries
$\ll n^{\varepsilon} (X / m^{1/2} + c / m^{1/4})$ primitive solutions. The sum over
$B_0 < c \le B$ is $\ll n^{\varepsilon} (X B^{1/2} + B^{7/4})$. The choice of $B_0$ and $B$
balances the terms:

| Term | Origin | Size |
| --- | --- | --- |
| $B_0 B$ | pairs with $y_1 \le B_0$ or $y_2 \le B_0$ (Step 1) | $n^{7/18}$ |
| $\sqrt{n / B}$ | pairs with $y_1 > B$ or $y_2 > B$ (Step 1) | $n^{7/18}$ |
| $B^{7/4}$ | term $Y_2 / c^{1/2}$ of Step 4 in the squared box | $n^{7/18}$ |
| $X B^{1/2}$ | term $Y_1 Y_2 / c^3$ of Step 4 in the squared box | $n^{13/36}$ |

So there are $\ll n^{7/18 + \varepsilon}$ primitive pairs. Step 2 and the reduction to active
pairs give $r(n) \ll n^{7/18 + \varepsilon}$.

### Map of `Proof.lean`

The sections of `Erdos943SevenEighteenths/Proof.lean` follow the steps above. All names are in
the namespace `Erdos943`.

| Part | Main declarations |
| --- | --- |
| Reduction to active pairs | `powerful_iff_exists_sq_mul_cube`, `card_quadReps_le`, `sumRep_le_of_card_activePairs_le` |
| Step 1: hyperbola split | `card_activePairs_sdiff_Ioc_le`, `card_largeReps_le_two_mul_sqrt` |
| Step 2: primitive divisor reduction | `mem_activePairs_iff_exists_primitive`, `card_activePairs_le_of_card_primitiveActivePairs_le` |
| Step 3: product trick | `exists_card_filter_primFibreReps_le_card_congReps`, `card_congReps_sq_le`, `card_filter_primFibreReps_sq_le` |
| Step 4: Fourier completion | `CompletionBound`, `completionBound_four` |
| Assembly | `sum_card_filter_primFibreReps_le`, `card_primitiveActivePairs_le_of_completionBound`, `sumRep_le_rpow_seven_eighteenths` |

Step 3 and the assembly assume the bound of Step 4 as the hypothesis `CompletionBound K`.
`completionBound_four` proves it for $K = 4$. The theorem
`sumRep_le_rpow_seven_eighteenths_of_completionBound` shows this dependence. The final forms
are `sumRep_le_rpow_seven_eighteenths_of_one_le` (the bound with a constant, for $n \ge 1$) and
`sumRep_isBigO_rpow_seven_eighteenths` (the big-O bound).

### Map of the other modules

The module docstrings of these files sketch their proofs.

| Module | Main declarations |
| --- | --- |
| `Wigert.lean` | `card_divisors_le_rpow_mul_pow`, `card_divisors_le_rpow_div_log_log`, `exists_isLittleO_card_divisors_le` |
| `Vojta.lean`: the primitive reduction | `PrimitiveBound`, `sumRep_le_rpow_of_primitiveBound`, `erdos_943_of_primitiveBound` |
| `Vojta.lean`: the conditional proof | `TruncatedVojta`, `exists_contact_of_sq_mul_cube_add_eq`, `card_paramReps_filter_lt_coprimePart_le`, `primitiveBound_of_truncatedVojta`, `erdos_943_of_truncatedVojta` |
| `Vojta.lean`: the rate | `TruncatedVojtaWith`, `sumRep_le_of_truncatedVojtaWith`, `sumRep_le_rpow_div_log_log_of_truncatedVojtaWith`, `exists_isLittleO_sumRep_le_of_truncatedVojtaWith` |
| `LowerBound.lean` | `two_pow_card_le_two_mul_sumRep`, `frequently_primeOneModFour_le`, `frequently_rpow_log_two_div_log_log_le_sumRep` |

## Verify the proof locally

You need [elan](https://github.com/leanprover/elan). It installs the toolchain named in
`lean-toolchain`. Run these commands from the repository root.

```bash
lake exe cache get   # download the Mathlib build files
lake build           # build the Challenge, the proof and the Solution
```

`lake build` ends with `Build completed successfully` and prints no warning. The `sorry` in
`Challenge.lean` is the intended statement hole. `lakefile.toml` turns off its warning in that
library only.

**Axioms.** List the axioms of the theorem:

```bash
printf 'import Solution\n#print axioms Erdos943.erdos_943.variants.upper_bound_seven_eighteenths\n' > /tmp/Axioms943.lean
lake env lean /tmp/Axioms943.lean
```

The expected output is:

```text
'Erdos943.erdos_943.variants.upper_bound_seven_eighteenths' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the standard axioms of Lean and Mathlib. A proof that used `sorry` would also list
`sorryAx`.

**Comparator.** Check that `Solution.lean` proves the statement of `Challenge.lean`, with the
same definitions and only the permitted axioms of `comparator.json`:

```bash
lake comparator                            # Linux, in a bubblewrap sandbox
lake comparator --inadvisably-no-sandbox   # macOS, which has no bubblewrap
```

The expected last line is `Your solution is okay!`. For the second entry, add
`--config=Further943/comparator.json`.

**Independent kernels.** Export the theorem with its dependencies. Then replay the export with
con-ron, Lean's `leanchecker` and NanoDa, which ship with the Lean toolchain.

```bash
lake env leanexport Solution -- Erdos943.erdos_943.variants.upper_bound_seven_eighteenths > /tmp/solution943.ndjson
lake env con-ron --jobs=2 --verified /tmp/solution943.ndjson
lake env leanchecker --from-export /tmp/solution943.ndjson
printf '{"use_stdin":false,"export_file_path":"/tmp/solution943.ndjson","permitted_axioms":["propext","Quot.sound","Classical.choice"],"unpermitted_axiom_hard_error":false,"num_threads":4,"nat_extension":true,"string_extension":true}\n' > /tmp/nanoda943.json
lake env nanoda_bin /tmp/nanoda943.json
```

Each command exits with code 0. con-ron prints `accepted ... declarations (--verified)`.
`leanchecker` prints `Lean default kernel accepts the solution`. NanoDa prints nothing.

## Soundness checks

On 2026-12-15, with Lean v4.36.0, the modules `Wigert`, `VojtaDefs`, `Vojta` and `LowerBound`
and the second entry in `Further943/` passed these checks. The other Lean files did not change.

- `lake --wfail build` reports no error and no warning.
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for every constant of
  `Wigert`, `Vojta` and `LowerBound`, auxiliary equation lemmas included, and for the five
  theorems of `Further943/Solution.lean`.
- `lake comparator --config=Further943/comparator.json` accepts the solution. On macOS it was
  run with `--challenge-from-export` and `--solution-from-export`, on exports made by
  `leanexport` with the same declaration list that Comparator uses. Without these options the
  run hung: the Solution export is about 500 MB.
- con-ron accepts the 67,456 declarations of the Solution export in `--verified` mode.
- `leanchecker` replays each new module from its `.olean` file.
- The new files contain no `sorry` outside the Challenge, and no `admit`, `axiom`, `opaque`,
  `unsafe`, `set_option`, `native_decide`, `implemented_by`, `extern`, notation or instance.
  Each Lean file has at most 2,653 lines. `Further943/Challenge.lean` has 265 lines and imports
  only Mathlib.

On 2026-12-10, with Lean v4.36.0, the repository passed these checks. They repeat the mechanical
checks of Palomar's submission pipeline, without its sandbox.

- `lake build` reports no error and no warning.
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for the theorem,
  `sumRep_le_rpow_seven_eighteenths_of_one_le` and `completionBound_four`.
- The 267 constants of the development, auxiliary ones included, contain no `axiom`, `opaque`
  or `unsafe` declaration. Their dependency closure of 24,144 constants reaches only the three
  axioms above.
- `lake comparator` accepts the solution. Its exports contain the 34 targets that Palomar
  exports.
- con-ron accepts the 22,947 declarations of the Solution export in `--verified` mode. NanoDa
  and `leanchecker --from-export` accept it too.
- `leanchecker` replays every module of the repository from its `.olean` file, one module per
  call. With several modules in one call, `leanchecker` v4.36.0 crashes on macOS, also for
  Mathlib modules alone.
- Palomar's source requirements hold. Every `.lean` file begins with `module` and has at most
  10,000 lines. `Challenge.lean` has 121 lines and imports only Mathlib.
- `Proof.lean` and `Solution.lean` contain no `sorry`, `admit`, `axiom`, `opaque`, `unsafe`,
  `set_option`, `native_decide`, `implemented_by`, `extern`, meta code, notation or instance.
  Their only attribute is `@[expose]` on the public section.
- A script checked that the definitions in `Challenge.lean` and `FCDefs.lean` are verbatim
  copies from formal-conjectures, and that the theorem text equals the proposed variant.

## Provenance and AI use

Adam Haytoumi directed the work. AI agents (Claude, by Anthropic, in Claude Code) wrote the
mathematics and the Lean code, and ported the proof from Lean v4.33.1 to v4.36.0. The Lean
kernel and the checkers above verified the proof. No human has independently reviewed the
mathematics. The statements of `TruncatedVojta` and `TruncatedVojtaWith` were checked against
Vojta's conjecture by an AI agent only. `formalization.yaml` records the same information.

## License

Apache License 2.0, see [`LICENSE`](LICENSE). The definitions in `Challenge.lean`,
`Erdos943SevenEighteenths/FCDefs.lean` and `Erdos943SevenEighteenths/FCLemmas.lean` come from
formal-conjectures, Copyright 2025 The Formal Conjectures Authors, also under the Apache
License 2.0.
