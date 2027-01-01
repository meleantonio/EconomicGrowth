/-
SPDX-License-Identifier: Unlicense
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Jones (2022) Empty Planet: primitives

Jones, C. I. (2022), *The End of Economic Growth? Unintended Consequences of a
Declining Population*, American Economic Review 112(11), 3489–3527,
DOI 10.1257/aer.20201605. Equations (1)–(3), pp. 3493–3494.

All parameters and initial values used below are strictly positive. Population
declines at the constant rate `η`. Output is `Y = A^σ N` and income per person
is `y = A^σ`.
-/

namespace JonesEmptyPlanet

open Real

/-- Population path `N(t) = N₀ exp(-η t)` of Jones (2022), used with (1)–(3). -/
noncomputable def population (N₀ η t : ℝ) : ℝ :=
  N₀ * exp (-η * t)

/-- Output `Y(t) = A(t)^σ N(t)`. -/
noncomputable def output (σ : ℝ) (A : ℝ → ℝ) (N₀ η t : ℝ) : ℝ :=
  A t ^ σ * population N₀ η t

/-- Income per person `y(t) = A(t)^σ`. -/
noncomputable def income (σ : ℝ) (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  A t ^ σ

/-- Initial income per person `y₀ = A₀^σ`. -/
noncomputable def income0 (A₀ σ : ℝ) : ℝ :=
  A₀ ^ σ

theorem population_pos {N₀ : ℝ} (hN : 0 < N₀) (η t : ℝ) :
    0 < population N₀ η t :=
  mul_pos hN (exp_pos _)

theorem population_zero (N₀ η : ℝ) : population N₀ η 0 = N₀ := by
  simp [population]

theorem income_eq_output_div {σ N₀ η t : ℝ} {A : ℝ → ℝ}
    (hN : 0 < N₀) :
    income σ A t = output σ A N₀ η t / population N₀ η t := by
  have hpop : population N₀ η t ≠ 0 := ne_of_gt (population_pos hN η t)
  unfold income output
  field_simp [hpop]

theorem income0_pos {A₀ σ : ℝ} (hA : 0 < A₀) : 0 < income0 A₀ σ :=
  rpow_pos_of_pos hA σ

theorem income_pos {σ t : ℝ} {A : ℝ → ℝ} (hA : 0 < A t) : 0 < income σ A t :=
  rpow_pos_of_pos hA σ

end JonesEmptyPlanet
