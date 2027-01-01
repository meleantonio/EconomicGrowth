# Source map: Jones (2022), Results 1 and 2

Charles I. Jones (2022), "The End of Economic Growth? Unintended Consequences of a
Declining Population", *American Economic Review* 112(11), 3489–3527,
DOI [10.1257/aer.20201605](https://doi.org/10.1257/aer.20201605).

Pages below are the published AER print. The formalization cites the paper; it
does not reproduce the article text. Lean names are relative to
`JonesEmptyPlanet`. The symbol `λ` is written `lam` in Lean.

All parameters and initial values used in the named results are strictly
positive: `α, σ, λ, β, η, A₀, N₀ > 0`. Population is
`N(t) = N₀ exp(-η t)`. Output is `Y(t) = A(t)^σ N(t)` and income per person is
`y(t) = A(t)^σ`, with `y₀ = A₀^σ`.

| Source (item, page) | Claim | Lean names |
| --- | --- | --- |
| Eq. (1)–(3), pp. 3493–3494 | Population, output, and income per person | `population`, `output`, `income`, `income0`, `income_eq_output_div` |
| p. 3493, `η = 0` | Constant population: `A(t) = A₀ exp(α N₀ t)`, `y(t) = y₀ exp(σ α N₀ t)`, both tend to `+∞` | `Contrast.knowledge`, `Contrast.incomePath`, `Contrast.knowledge_solves`, `Contrast.contrast_eta_zero` |
| Result 1, p. 3494; Appendix A1, p. 3516 | ODE `Ȧ/A = α N(t)`; closed form `A(t) = A₀ exp((g_{A0}/η)(1-exp(-η t)))`; uniqueness by differentiating `log A(t) + (g_{A0}/η) exp(-η t)` | `Result1.knowledge`, `Result1.knowledge_solves`, `Result1.knowledge_unique`, `Result1.result1` |
| Result 1, Empty Planet limits | `A(t) → A₀ exp(g_{A0}/η)`, `y(t) → y₀ exp(g_{y0}/η)`; positive growth rates tending to 0; strict increase | `Result1.knowledge_tendsto_star`, `Result1.income_tendsto_star`, `Result1.knowledge_growth_pos`, `Result1.knowledge_growth_tendsto_zero`, `Result1.knowledge_strictMonoOn`, `Result1.income_strictMonoOn` |
| Eq. (4)–(6), p. 3495; Result 2, pp. 3495–3496; Appendix A2, pp. 3517–3518 | ODE `Ȧ/A = α N(t)^λ A(t)^{-β}`; closed forms for `A(t)` and `y(t)`; uniqueness by differentiating `A(t)^β + (β α N₀^λ /(λ η)) exp(-λ η t)` | `Result2.knowledge`, `Result2.incomePath`, `Result2.knowledge_solves`, `Result2.knowledge_unique`, `Result2.result2` |
| Eq. (7), p. 3496 | Empty Planet limits `A*` and `y*` | `Result2.knowledgeStar`, `Result2.incomeStar`, `Result2.knowledge_tendsto_star`, `Result2.income_tendsto_star` |
| p. 3496, transition growth | `ẏ/y = g_{y0} (y/y₀)^{-λ/γ} exp(-λ η t) = g_{y0} exp(-λ η t) / (1 + (g_{y0}/(γ η))(1-exp(-λ η t)))`; positive, strictly decreasing, strictly below `g_{y0} exp(-λ η t)` for `t>0`, and tends to 0 | `Transition.incomeGrowth_eq_ratio`, `Transition.incomeGrowth_eq_closed`, `Transition.incomeGrowth_pos`, `Transition.incomeGrowth_strictAntiOn`, `Transition.incomeGrowth_lt_frozen`, `Transition.incomeGrowth_tendsto_zero`, `Transition.transition_growth` |
| Bridge, `λ = 1`, `β → 0⁺` | Result 2 `A(t)` converges to Result 1 `A(t)`, and Result 2 `A*` converges to Result 1 `A*` | `Bridge.tendsto_knowledgeBeta`, `Bridge.tendsto_knowledgeStarBeta`, `Bridge.beta_to_zero` |

## Encoding notes

Differentiability is imposed at every date `t ≥ 0` by `DifferentiableAt ℝ A t`.
The ODE is written with `deriv A t`. The closed forms are `C¹` on `[0, ∞)`.

The bridge is proved for the ideas path and the ideas limit. The corresponding
income statements follow by raising to the power `σ`, but they are not stated
as separate theorems.

Results 3 and later in Jones (2022) are outside the scope of this project.
