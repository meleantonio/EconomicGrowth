# Acemoglu–Restrepo (2018) static task equilibrium in Lean

This is the `AcemogluRestrepo2018/` proof project in
[LeanEconomics/EconomicGrowth](https://github.com/meleantonio/EconomicGrowth).
Run the commands below from this directory: `cd AcemogluRestrepo2018` from the
repository root. [Return to the growth library index](../README.md).

Checked formalization of the **symmetric-productivity CES baseline** of
Acemoglu and Restrepo (2018), with **89 theorems** and audits of **107
declarations**. Factor supplies `K, L > 0`, task productivities `A_K, A_L > 0`,
elasticity `σ > 0` with `σ ≠ 1`, and automated task share `θ ∈ (0, 1)`.

Primary source: Daron Acemoglu and Pascual Restrepo (2018), "The Race between
Man and Machine: Implications of Technology for Growth, Factor Shares, and
Employment", *American Economic Review* 108(6), 1488–1542,
[DOI 10.1257/aer.20160696](https://doi.org/10.1257/aer.20160696).

Internal proposition and page locations were **not verified** against the AER
full text. This library formalises the symmetric-productivity CES baseline
with constant `A_K, A_L > 0`. It does **not** formalise the general task
comparative-advantage schedule `γ_L(i)/γ_K(i)` integral. See the
[source map](docs/source-map.md).

## What is proved

The CES exponent is `p = (σ - 1)/σ`. Task outputs, the CES kernel, output,
competitive prices, the labour share, and the adoption threshold are

```
y_K(θ) = A_K K / θ,          y_L(θ) = A_L L / (1 - θ),
u(θ) = θ y_K(θ)^p + (1-θ) y_L(θ)^p
     = θ^{1/σ} (A_K K)^p + (1-θ)^{1/σ} (A_L L)^p,
Y(θ) = u(θ)^{1/p},
R = ∂Y/∂K,                   W = ∂Y/∂L,
s_L(θ) = W L / Y,
θ* = A_K K / (A_K K + A_L L).
```

The closed-form prices are proved equal to the actual partial derivatives of
`Y`. The main theorems are:

1. `cost_minimising_adoption`: `R/A_K < W/A_L ↔ y_K > y_L ↔ θ < θ*`.
2. `productivity_effect_log_deriv` and `productivity_effect_pos_iff`:
   the log-output derivative identity, positive if and only if `θ < θ*`,
   covering both `σ > 1` and `0 < σ < 1`.
3. `labour_share_eq` and `labour_share_strictAntiOn`: the closed form of
   `s_L` and its strict decrease on `(0, 1)`. Automation (`I` rising, `N`
   fixed) strictly lowers `s_L`; reinstatement (`N` rising, `I` fixed)
   strictly raises `s_L`.
4. `wage_log_deriv_decomp` and `wage_log_deriv_closed`: the wage
   decomposition. `exists_wage_reducing_automation` gives a left
   neighbourhood of `θ*` on which output rises, the labour share falls, and
   the wage falls. If `σ > 1`, `gross_substitutes_wage_reducing_automation`
   gives the same signs on `[1/σ, θ*)`.
5. `Witness.exact_rational_witness`: at `σ = 1/2`, `A_K K = 2`, `A_L L = 1`,
   `θ = 1/2`, one has `d log Y / dθ = 4/3`, `s_L = 2/3`,
   `d s_L / dθ = -16/9`, and `d log W / dθ = -4/3`.

## Library map

| Module | Theorems | Contents |
| --- | ---: | --- |
| [Model](AcemogluRestrepo2018/Model.lean) | 25 | Primitives, positivity, threshold comparisons |
| [Prices](AcemogluRestrepo2018/Prices.lean) | 7 | `R` and `W` as partial derivatives of `Y` |
| [Adoption](AcemogluRestrepo2018/Adoption.lean) | 5 | Cost-minimising adoption |
| [Productivity](AcemogluRestrepo2018/Productivity.lean) | 9 | Productivity effect of automation |
| [LabourShare](AcemogluRestrepo2018/LabourShare.lean) | 11 | Displacement versus reinstatement |
| [Wages](AcemogluRestrepo2018/Wages.lean) | 10 | Wage decomposition and wage-reducing automation |
| [Witness](AcemogluRestrepo2018/Witness.lean) | 22 | Exact rational witness at `σ = 1/2` |

Import `AcemogluRestrepo2018`.

## Reproduce the verification

Install [Lean through elan](https://github.com/leanprover/elan) and Python 3.12+,
then run from this project directory:

```sh
lake exe cache get
python scripts/verify.py
```

Lean and Mathlib are pinned to **v4.34.0**, matching `SolowSwan/lean-toolchain`
and `SolowSwan/lakefile.toml`, with transitive revisions in `lake-manifest.json`.
The script builds the library, freshly recompiles the proof sources without
importing their compiled project modules, and checks 107 declarations,
including all 89 theorems. Only Lean's standard `propext`, `Classical.choice`,
and `Quot.sound` are allowed. Warnings, failed proofs, and placeholder axioms
fail verification.

The checked source hashes, theorem names, and axiom lists are recorded in
[verification/verification.json](verification/verification.json).

## License

Our original work is dedicated to the public domain under
[The Unlicense](UNLICENSE). External dependencies and the cited paper retain
their own terms; see [third-party notices](THIRD_PARTY_NOTICES.md).
