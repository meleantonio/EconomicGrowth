# Jones (2022) Empty Planet in Lean

This is the `JonesEmptyPlanet/` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/LeanEconomics/EconomicGrowth).
Run the commands below from this directory: `cd JonesEmptyPlanet` from the
repository root. [Return to the growth library index](../README.md).

A checked formalization of Results 1 and 2 in Charles I. Jones (2022),
*The End of Economic Growth? Unintended Consequences of a Declining Population*,
*American Economic Review* 112(11), 3489–3527,
[DOI 10.1257/aer.20201605](https://doi.org/10.1257/aer.20201605).
The library contains **87 theorems**. It proves the closed forms, uniqueness,
Empty Planet limits, the constant-population contrast, the Result 2 transition
growth rate, and the `λ = 1`, `β → 0⁺` bridge from Result 2 to Result 1.

Start with the [source map](docs/source-map.md). The main statements are
`JonesEmptyPlanet.Result1.result1`, `JonesEmptyPlanet.Contrast.contrast_eta_zero`,
`JonesEmptyPlanet.Result2.result2`, `JonesEmptyPlanet.Transition.transition_growth`,
and `JonesEmptyPlanet.Bridge.beta_to_zero`.

## Model

Population declines at rate `η > 0`:

$$N(t)=N_0 e^{-\eta t}.$$

Output and income per person are

$$Y(t)=A(t)^\sigma N(t),\qquad y(t)=A(t)^\sigma.$$

Result 1 is the endogenous-growth ODE `Ȧ/A = α N(t)`. Result 2 is the
semi-endogenous ODE `Ȧ/A = α N(t)^λ A(t)^{-β}`. Both are solved on `[0,∞)`
under strictly positive parameters and initial values.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Model](JonesEmptyPlanet/Model.lean) | 5 | Population, output, income per person |
| [Calculus](JonesEmptyPlanet/Calculus.lean) | 4 | Uniqueness on `[0,∞)` and exponential limits |
| [Result1](JonesEmptyPlanet/Result1.lean) | 23 | Endogenous growth, uniqueness, Empty Planet limits |
| [Contrast](JonesEmptyPlanet/Contrast.lean) | 11 | Constant population `η = 0` |
| [Result2](JonesEmptyPlanet/Result2.lean) | 25 | Semi-endogenous growth, uniqueness, equation (7) |
| [Transition](JonesEmptyPlanet/Transition.lean) | 11 | Result 2 income growth rate |
| [Bridge](JonesEmptyPlanet/Bridge.lean) | 8 | `λ = 1`, `β → 0⁺` passage to Result 1 |

Import `JonesEmptyPlanet`.

## Reproduce the verification

Install [Lean through elan](https://github.com/leanprover/elan) and Python 3.12+,
then run from this project directory:

```sh
lake exe cache get
python scripts/verify.py
```

Lean and Mathlib are pinned to **v4.34.0**, with transitive revisions in
`lake-manifest.json`. The script builds the library, freshly recompiles the
proof sources without importing their compiled project modules, and checks
each named declaration's axiom dependencies. Only Lean's standard `propext`,
`Classical.choice`, and `Quot.sound` are allowed. Warnings, failed proofs, and
placeholder axioms fail verification.

The checked source hashes, theorem names, and axiom lists are recorded in
[verification/verification.json](verification/verification.json).

## License

Our original work is dedicated to the public domain under
[The Unlicense](UNLICENSE). External dependencies and the cited paper retain
their own terms; see [third-party notices](THIRD_PARTY_NOTICES.md).
