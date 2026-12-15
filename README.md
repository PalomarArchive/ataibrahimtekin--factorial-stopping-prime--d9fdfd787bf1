# The stopping prime and the minimal gcd of decompositions n! = a·u²

A Lean 4 formalization, prepared for the [Palomar](https://palomar-registry.org/)
registry of machine-checked mathematics.

## What is proved

For a natural number `n`, consider the decompositions `n! = a·u²` with `a ≤ u`
(equivalently `a³ ≤ n!`). For a cutoff `b` let

    A_n(b) = ∏_{p ≤ b, e_p odd} p · ∏_{b < p ≤ n, e_p odd} p^{e_p},

where `e_p` is the exponent of the prime `p` in `n!`. The *stopping prime*
`p*(n)` is the least `b` with `A_n(b)³ ≤ n!`. A *candidate prime* is a prime whose
exponent in `n!` is odd and at least 3. Write `γ` for the Euler–Mascheroni
constant and `C = e^{γ+2/3}/2 ≈ 1.7345`.

`Challenge.lean` states, and `Solution.lean` proves:

| Lean name | Statement |
|---|---|
| `StoppingPrime.feasible_exists_iff` | a decomposition `n! = a·u²` with `a³ ≤ n!` exists if and only if `n ∉ {2, 3, 4, 5, 7, 8, 13}` |
| `StoppingPrime.stop_exists_iff` | the stopping cutoff exists for exactly the same `n` |
| `StoppingPrime.positive_stop_candidate` | for every `n`, a positive stopping cutoff is a candidate prime |
| `StoppingPrime.stoppingPrime_limit` | `p*(n) / n^{1/3} → C` |
| `StoppingPrime.stop_eventually_candidate` | for all large `n` the stopping cutoff exists and is a candidate prime |
| `StoppingPrime.minimal_gcd_eventually` | for all large `n` the least `gcd(a, u)` over all decompositions is the product of the candidate primes `≤ p*(n)`, attained at `a = A_n(p*(n))` |
| `StoppingPrime.log_minimal_gcd_limit` | `log(G_n) / n^{1/3} → C/2`, where `G_n` is that least gcd |
| `StoppingPrime.large_gcd_eventually` | for all large `n` every decomposition has `gcd(a, u) > n²` |
| `StoppingPrime.brocard_first_two` | for all large `n`: if `n! + 1 = m²` and `n! = D·z²` with `D ≥ 2`, `z > 0`, then `(m, z)` is the first or second term of the solution sequence of the Pell equation `m² − D·z² = 1` |

Limits of the results:

- The first three statements hold for every `n`. The other six are about all
  sufficiently large `n`, and no explicit threshold is proved.
- The last statement does not decide whether Brocard's equation has solutions
  beyond `n = 4, 5, 7`.
- Only the axioms `propext`, `Quot.sound` and `Classical.choice` are used.

## Layout

- `Challenge.lean`: definitions and statements only (the file to audit).
- `Solution.lean`: the same definitions and statements, with proofs taken from
  the development.
- `StoppingPrime/`: the proof development.
  - `PrimeFrequency`, `SecondPhase`, `LowerEstimate`, `UpperRange`,
    `UpperFrequency`, `CutParameters`, `ErrorLimit`, `GeneralHead`, `TailGlue`,
    `TailSmooth`, `TailResidual`, `PolyHead3`, `MainTheorem`: the limit of the
    stopping prime.
  - `GcdMinimum`, `GcdGrowth`, `GcdSummary`: structure and growth of the
    minimal gcd.
  - `BrocardPell`, `GcdBrocard`: the application to Brocard's equation.
  - `Existence`: a feasible decomposition exists exactly for `n ∉ {2, 3, 4, 5, 7, 8, 13}`.
- `PrimeNumberTheoremAnd/`: thirteen modules copied from
  [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd)
  at commit `471f10c8164d59ed782680c5cd5d884e632e43c9` (Apache-2.0), ending with
  `MediumPNT`. The proofs are unchanged; blueprint annotations were removed and
  the files were adjusted to build with the Mathlib revision pinned here.
- `comparator.json`, `formalization.yaml`: Palomar configuration and metadata.
- `numerics/`: Python programs and their outputs for the numerical statements
  of the accompanying paper (tables, checks for all `n ≤ 10^6`). They are not
  part of the Lean proof; see `numerics/README.txt`.

Inside `StoppingPrime/` the declarations live in the namespaces `AsalSecim` and
`Brocard`, and some comments are in Turkish.

## Checking it

Lean `v4.37.0-rc2` and Mathlib `ef744b5f99a199e11bcdcb3efc88fd3e1546653f` are
pinned by `lean-toolchain` and `lake-manifest.json`.

    python3 scripts/check-lean-sources.py
    lake exe cache get
    lake build
    ruby scripts/validate-formalization.rb
    ./scripts/verify-comparator.sh

The last command needs Linux and `bwrap`. It runs `lake comparator`, which
checks that `Solution.lean` proves exactly the statements of `Challenge.lean`
and replays the proof in the Lean kernel, NanoDa and con-ron.

## Origin, AI involvement and review

The results are first presented here; there is no published source. An
unpublished manuscript by the author contains written proofs. A literature
search (arXiv, OEIS, open web, December 2026) found no earlier publication of
these results; MathSciNet and zbMATH were not searched.

The mathematics and the Lean code were produced with substantial AI assistance
under the author's direction; `formalization.yaml` records the tools. No human
mathematician other than the author has reviewed the work. Registration in
Palomar means that the Lean proof was checked mechanically and that an automated
review found no blocking problem; it is not peer review.

Submissions to Palomar are made at <https://submit.palomar-registry.org/>.

## Licence

Apache-2.0, see `LICENSE`. The files under `PrimeNumberTheoremAnd/` come from
the PrimeNumberTheoremAnd project, also under Apache-2.0, and remain the work of
its authors.
