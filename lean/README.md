# Average sensitivity at fixed degree

The Lean 4 project in this folder proves that for each fixed natural number
$d$, the supremum of the average sensitivity of the signs of real polynomials
of degree at most $d$, divided by $\sqrt n$, tends to $d\sqrt{2/\pi}$.

AI systems wrote this Lean development. No person has checked it.

## Build

Install [Elan](https://lean-lang.org/install/) and Git. Run the following
commands in this folder. The first build needs network access.

```sh
lake exe cache get
lake build Sharp
lake env lean -M 5000 -j1 Sharp.lean
```

The checked-in toolchain selects Lean 4.33.1. The manifest pins Mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474` and fixes the other dependencies.
Keep the manifest unchanged when reproducing the build. On a machine with
limited memory, set `LEAN_NUM_THREADS=1` before building.

## Check the result

[Sharp.lean](Sharp.lean) imports the theorem and the supplementary results.
The last command above prints the theorem types and axiom reports. The
expected axiom list for both main theorems is
`[propext, Classical.choice, Quot.sound]`.

* [Sharp/Statement.lean](Sharp/Statement.lean) defines the sign cube, the
  coordinate flip, the positive tie convention, average sensitivity and
  the simultaneous upper and lower bounds.
* [Sharp/Supremum.lean](Sharp/Supremum.lean) defines the supremum and
  relates the two formulations.
* [Sharp/Result.lean](Sharp/Result.lean) proves `Sharp.sharp` (eventual
  inequalities) and `Sharp.sharp_limit` (the normalized supremum limit).

## Dependency credit

[Sharp/Coarse.lean](Sharp/Coarse.lean) uses `GradingGap.polynomial_five`
from Nikita Lebedev's [ptf-sensitivity](https://github.com/NLebedev/ptf-sensitivity/tree/a03d2eb2a3ac7976c3a63b5fe6e71f836c98d074),
which builds on the work of Max Petersen and the upstream contributors
identified in its notice. Lake fetches this dependency at the pinned
revision. The dependency's unmodified [Apache 2.0 license](third_party/ptf-sensitivity/LICENSE)
and [notice](third_party/ptf-sensitivity/NOTICE) are included here.
