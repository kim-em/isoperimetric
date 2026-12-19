# The classical planar isoperimetric theorem in Lean 4

> **Status: complete.** The full theorem below is proved, with no `sorry`.
> It is verified on **Lean v4.37.1 / Mathlib v4.37.1** (commit `58f6e1a`).

For every continuous rectifiable simple closed planar curve, this repository
proves `4 * π * A ≤ L²`, with equality **if and only if its image is a circle
of positive radius**. Both orientations, nonconvex curves, and arbitrary
continuous rectifiable parametrizations are covered.

The public theorem in [Main.lean](Isoperimetric/Main.lean) is:

```lean
theorem Isoperimetric.classical_isoperimetric
    (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (hcontinuous : ContinuousOn γ (Set.Icc 0 1))
    (hclosed : γ 0 = γ 1)
    (hsimple : Set.InjOn γ (Set.Ico 0 1))
    (hrectifiable : BoundedVariationOn γ (Set.Icc 0 1)) :
    4 * Real.pi * area γ ≤ length γ ^ 2 ∧
      (4 * Real.pi * area γ = length γ ^ 2 ↔
        ∃ (c : Plane) (r : ℝ), 0 < r ∧ trace γ = Metric.sphere c r)
```

[Statement.lean](Isoperimetric/Statement.lean) defines `trace γ = γ '' Icc 0 1`,
`length γ = (eVariationOn γ (Icc 0 1)).toReal`, and
`area γ = (volume (enclosed γ)).toReal`. The enclosed set is defined directly
using Mathlib connected components: points
outside the trace with bounded complement component. This agrees definitionally
with MovingSofa's genuine Jordan interior.
[Jordan.lean](Isoperimetric/Jordan.lean) proves measurability, boundedness, finite
volume, finite variation, and positive length. No smoothness, orientation, or
analytic identity is assumed by the final theorem. The original specification
is retained unchanged in [GOAL.txt](GOAL.txt).

## Proof

- The interval loop descends to a Jordan curve on the circle. MovingSofa's
  Jordan separation gives its interior and frontier. Splitting into two
  injective arcs in [BoundaryLength.lean](Isoperimetric/BoundaryLength.lean)
  identifies Hausdorff boundary length with total variation.
  [BoundaryInequality.lean](Isoperimetric/BoundaryInequality.lean) reconciles raw
  and normalized Hausdorff measure explicitly.
- [Inequality.lean](Isoperimetric/Inequality.lean) specializes Humanfia's complete
  geometric isoperimetric inequality to the Jordan interior in dimension two.
- [Parametrization.lean](Isoperimetric/Parametrization.lean) and
  [Energy.lean](Isoperimetric/Energy.lean) construct an absolutely continuous
  Lipschitz loop with speed `L` almost everywhere, preserving image, length,
  interior and area. [SignedArea.lean](Isoperimetric/SignedArea.lean) proves signed
  Stieltjes area is preserved too. The normalized loop’s energy is `L²`.
- [Topology/Orientation.lean](Isoperimetric/Topology/Orientation.lean) derives
  winding orientation from the geometric hypotheses. At a regular arclength
  point a short normal segment meets the curve once. A continuous argument
  calculation proves a unit winding jump across it. Jordan separation, local
  constancy, and vanishing in the unbounded component give interior winding
  uniformly `1` or `-1`. [GeometricArea.lean](Isoperimetric/GeometricArea.lean)
  then applies MovingSofa's area theorem to identify the signed boundary functional
  with actual Lebesgue area, handling reversal explicitly.
- [Analysis/Wirtinger.lean](Isoperimetric/Analysis/Wirtinger.lean) extends Fourier
  integration by parts and sharp Wirtinger to absolute continuity with an `L²`
  derivative. [Analysis/Loop.lean](Isoperimetric/Analysis/Loop.lean) and the rest of
  the analytic layer work for any closed absolutely continuous loop with L² velocity,
  independently of Jordan geometry. [Rigidity.lean](Isoperimetric/Rigidity.lean)
  applies these results to the arclength loop. The planar estimate and completion
  of squares force the rotational ODE almost everywhere at equality. Absolute continuity solves this ODE with
  an integrating factor; its image is a positive-radius circle.
- [Circle.lean](Isoperimetric/Circle.lean) and
  [CircleInterior.lean](Isoperimetric/CircleInterior.lean) prove circle length
  `2 * π * r` and genuine interior area `π * r²`, including the equality converse
  for every permitted parametrization with that image.

## Build and audit

Install Elan, then run:

```sh
bash scripts/prepare-dependencies.sh
bash scripts/check.sh
```

The default build compiles every local mathematical module and only the needed
dependency modules. [AxiomAudit.lean](AxiomAudit.lean) checks all public and private
local theorems,
the final inequality and equality characterization, and essential reused bridges.
Only `propext`, `Classical.choice`, and `Quot.sound` are allowed.
[StatementCheck.lean](StatementCheck.lean) separately checks the final statement
and finiteness against literal Mathlib expressions, without the project's
geometric definitions. Every local module runs Mathlib’s standard linters, with
warnings treated as errors.
CI enforces this build, the audit, and absence of local proof placeholders or
bypasses. [scripts/replay-kernel.sh](scripts/replay-kernel.sh)
exports the final declarations and their proof dependencies, then replays them
with Lean's kernel from an empty environment. CI runs this separately; it also
works locally after the build. Humanfia's incomplete `Challenge` benchmark
template is excluded from the import closure.

## Pins and credits

Formalization by Kim Morrison, with Codex assistance, using Mathlib, Humanfia's
Lean Eval archive, Dean Cureton's MovingSofa library, Rado Kirov's `jordan_pick`
Jordan/Brouwer development, and TauCeti. Local analytic proofs include
attributed adaptations of Mathlib's Fourier coefficient algebra and TauCeti's
Parseval argument, strengthened to absolute continuity.

| Source | Exact revision |
| --- | --- |
| Lean | `v4.37.1` |
| Mathlib | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` (tag `v4.37.1`) |
| [Humanfia Lean Eval archive](https://huggingface.co/datasets/humanfia-lab/lean-eval-source/tree/6a6d9f67a91d546677321aeea559c2857b697635/problems/isoperimetric_inequality) | `6a6d9f67a91d546677321aeea559c2857b697635` |
| [MovingSofa](https://github.com/deancureton/MovingSofa/tree/4d5569131940815f47a9ccf3e90a4c5043c56127) (vendored subset) | `4d5569131940815f47a9ccf3e90a4c5043c56127` |
| [`jordan_pick`](https://github.com/rkirov/jordan_pick/tree/b3c9b7cf7358bf81a077d78ad67e6e8247869ddd) | `b3c9b7cf7358bf81a077d78ad67e6e8247869ddd` |

MovingSofa's README attributes its Lean code to Codex and Claude Code under Dean
Cureton's direction. Its Jordan separation uses `jordan_pick`, directed by Rado
Kirov. Humanfia identifies the reused inequality as a Humanize submission; the
archive does not name an individual proof author. Its README carries
`UNLICENSED © Zijian Zhang`; this repository's Apache-2.0 license covers local
code and does not relicense that external dependency.

All transitive pins are in `lake-manifest.json`. Humanfia is a Git dependency
with package subdirectory `problems/isoperimetric_inequality`, not vendored.
[Its compatibility patch](patches/humanfia-compat.patch) replaces one
`ae_restrict_iff` rewrite with `ae_restrict_mem`, renames two induction
alternatives to `zero`/`succ`, and splits one `exact` that times out on Lean
v4.37.1, changing no definition or statement. The archive is cloned without partial-clone filters because its
promised-blob fetches fail with HTTP 500.

The preparation script checks source pins and applies the Humanfia patch idempotently.
The 43 MovingSofa modules this proof imports (the import closure of the six
modules it uses) are vendored under [vendor/moving-sofa](vendor/moving-sofa),
with MovingSofa's Apache-2.0 [LICENSE](vendor/moving-sofa/LICENSE), as the
in-package library `MovingSofa`, built with MovingSofa's own (default) options.
They are unchanged from the revision above except for one Mathlib API update in
`MovingSofa/ForMathlib/Analysis/Complex/DiskIntegral.lean`. The rest of MovingSofa,
including its vendored GerverSofa, LeanPool and TauCeti and its leancert
dependency, is not needed. `jordan_pick` is now a direct dependency at the
revision MovingSofa pinned. TauCeti is credited for the local
[Wirtinger](https://github.com/TauCetiProject/TauCeti/blob/8014353f314435299acce5b6faa19d781530cfa2/TauCeti/Analysis/Fourier/Wirtinger.lean)
adaptation rather than required as an additional package.

## Lean toolchain

This repository tracks **stable Lean releases** (not release candidates). Bumps
are made by Kim Morrison's toolchain-bump agent and are merged once CI (build,
axiom audit, and kernel replay) is green. Each bump is gated on a matching
Mathlib release tag. The vendored MovingSofa modules and the Humanfia patch are
fixed here as needed. `jordan_pick` stays at its pinned revision, compiled against
this repository's Mathlib, unless it stops compiling.

## Catalogue comparison

This proves the full rectifiable simple closed curve scope of
[Freek Wiedijk's HOL Light entry 43](https://www.cs.ru.nl/~freek/100/hol.html#43)
and [HOL Light's `ISOPERIMETRIC_THEOREM`](https://github.com/jrh13/hol-light/blob/master/100/isoperimetric.ml),
and also proves the circle converse and positivity of its radius.
A ready-to-send catalogue entry is provided in [CATALOGUE.txt](CATALOGUE.txt).
