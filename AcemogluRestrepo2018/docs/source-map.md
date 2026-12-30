# Source map: Acemoglu and Restrepo (2018)

Daron Acemoglu and Pascual Restrepo (2018), "The Race between Man and Machine:
Implications of Technology for Growth, Factor Shares, and Employment",
*American Economic Review* 108(6), 1488–1542,
[DOI 10.1257/aer.20160696](https://doi.org/10.1257/aer.20160696).

Internal proposition and page locations were **not verified** against the AER
full text. Every correspondence below is therefore marked **unverified**.

This library formalises the **symmetric-productivity CES baseline** with
constant `A_K, A_L > 0`. It does **not** formalise the general task
comparative-advantage schedule `γ_L(i)/γ_K(i)` integral.

Lean names are relative to namespace `AcemogluRestrepo2018`, except the
witness declarations, which live in `AcemogluRestrepo2018.Witness`.

| Source claim (unverified location) | Lean names |
| --- | --- |
| Symmetric CES primitives: `K, L, A_K, A_L > 0`, `σ > 0`, `σ ≠ 1`, `θ ∈ (0, 1)`, `p = (σ-1)/σ` | `p`, `yK`, `yL`, `u`, `Y`, `R`, `W`, `labourShare`, `thetaStar`, `automatedShare` |
| Task outputs `y_K(θ) = A_K K / θ`, `y_L(θ) = A_L L / (1-θ)` and the two writings of `u(θ)` | `u_term_K`, `u_term_L`, `u_eq_task_sum` |
| Competitive prices equal `∂Y/∂K` and `∂Y/∂L` | `hasDerivAt_Y_K`, `hasDerivAt_Y_L`, `rental_eq_deriv_Y`, `wage_eq_deriv_Y` |
| Cost-minimising adoption: `R/A_K < W/A_L ↔ y_K > y_L ↔ θ < θ*` | `cost_minimising_adoption` |
| Productivity effect: `d log Y / dθ = (1/(σ-1)) ((y_K)^p - (y_L)^p) / u`, positive iff `θ < θ*` | `productivity_effect_log_deriv`, `productivity_effect_pos_iff` |
| Labour-share closed form and strict decrease in `θ` | `labour_share_eq`, `labour_share_strictAntiOn` |
| Automation lowers `s_L`; reinstatement raises `s_L` | `automation_lowers_labour_share`, `reinstatement_raises_labour_share` |
| Wage decomposition and closed form | `wage_log_deriv_decomp`, `wage_log_deriv_closed` |
| Left neighbourhood of `θ*` with `Y' > 0`, `s_L' < 0`, `W' < 0` | `exists_wage_reducing_automation` |
| If `σ > 1`, the same signs on `[1/σ, θ*)` | `gross_substitutes_wage_reducing_automation` |
| Exact rational witness at `σ = 1/2`, `A_K K = 2`, `A_L L = 1`, `θ = 1/2` | `Witness.exact_rational_witness` |

The paper's dynamic equilibrium, endogenous technology, and general
`γ_L(i)/γ_K(i)` assignment are outside this library.
