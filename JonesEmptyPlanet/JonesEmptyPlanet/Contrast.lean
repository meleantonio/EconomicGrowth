/-
SPDX-License-Identifier: Unlicense
-/
import JonesEmptyPlanet.Result1
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contrast: constant population (`η = 0`)

Jones (2022), p. 3493. With constant population the endogenous-growth ODE
`Ȧ / A = α N₀` produces exponential ideas and income paths that diverge.
-/

namespace JonesEmptyPlanet.Contrast

open Filter Real Topology
open JonesEmptyPlanet JonesEmptyPlanet.Result1

/-- Constant-population ideas path `A(t) = A₀ exp(α N₀ t)`. -/
noncomputable def knowledge (A₀ α N₀ t : ℝ) : ℝ :=
  A₀ * exp (α * N₀ * t)

/-- Constant-population income path `y(t) = y₀ exp(σ α N₀ t)`. -/
noncomputable def incomePath (A₀ σ α N₀ t : ℝ) : ℝ :=
  knowledge A₀ α N₀ t ^ σ

theorem knowledge_pos {A₀ α N₀ t : ℝ} (hA : 0 < A₀) :
    0 < knowledge A₀ α N₀ t :=
  mul_pos hA (exp_pos _)

theorem knowledge_zero (A₀ α N₀ : ℝ) : knowledge A₀ α N₀ 0 = A₀ := by
  simp [knowledge]

theorem hasDerivAt_knowledge (A₀ α N₀ t : ℝ) :
    HasDerivAt (knowledge A₀ α N₀)
      (knowledge A₀ α N₀ t * (α * N₀)) t := by
  have hinner : HasDerivAt (fun u : ℝ => α * N₀ * u) (α * N₀) t := by
    simpa using (hasDerivAt_id t).const_mul (α * N₀)
  convert! hinner.exp.const_mul A₀ using 1
  unfold knowledge
  ring

theorem knowledge_ode {A₀ α N₀ t : ℝ} (hA : 0 < A₀) :
    deriv (knowledge A₀ α N₀) t / knowledge A₀ α N₀ t = α * N₀ := by
  have hpos := knowledge_pos (A₀ := A₀) (α := α) (N₀ := N₀) (t := t) hA
  rw [(hasDerivAt_knowledge A₀ α N₀ t).deriv]
  exact mul_div_cancel_left₀ _ (ne_of_gt hpos)

theorem population_const (N₀ t : ℝ) : population N₀ 0 t = N₀ := by
  simp [population]

/-- The constant-population closed form solves the `η = 0` ODE. -/
theorem knowledge_solves {A₀ α N₀ : ℝ} (hA : 0 < A₀) :
    knowledge A₀ α N₀ 0 = A₀ ∧
      (∀ t, 0 < knowledge A₀ α N₀ t) ∧
      (∀ t, DifferentiableAt ℝ (knowledge A₀ α N₀) t) ∧
      ∀ t, deriv (knowledge A₀ α N₀) t / knowledge A₀ α N₀ t =
        α * population N₀ 0 t :=
  ⟨knowledge_zero A₀ α N₀, fun _ => knowledge_pos hA,
    fun t => (hasDerivAt_knowledge A₀ α N₀ t).differentiableAt,
    fun t => by
      rw [knowledge_ode hA, population_const]⟩

theorem incomePath_eq {A₀ σ α N₀ t : ℝ} (hA : 0 < A₀) :
    incomePath A₀ σ α N₀ t =
      income0 A₀ σ * exp (σ * α * N₀ * t) := by
  unfold incomePath knowledge income0
  rw [mul_rpow hA.le (exp_pos _).le]
  have hexp : exp (α * N₀ * t) ^ σ = exp (σ * (α * N₀ * t)) := by
    rw [rpow_def_of_pos (exp_pos _), log_exp, mul_comm]
  rw [hexp]
  ring_nf

theorem incomePath_zero {A₀ σ α N₀ : ℝ} :
    incomePath A₀ σ α N₀ 0 = income0 A₀ σ := by
  simp [incomePath, knowledge_zero, income0]

theorem knowledge_tendsto_atTop {A₀ α N₀ : ℝ}
    (hA : 0 < A₀) (hα : 0 < α) (hN : 0 < N₀) :
    Tendsto (knowledge A₀ α N₀) atTop atTop := by
  have hrate : 0 < α * N₀ := mul_pos hα hN
  have hlin : Tendsto (fun t : ℝ => α * N₀ * t) atTop atTop :=
    Tendsto.const_mul_atTop hrate tendsto_id
  exact (tendsto_exp_atTop.comp hlin).const_mul_atTop hA

theorem income_tendsto_atTop {A₀ σ α N₀ : ℝ}
    (hA : 0 < A₀) (hσ : 0 < σ) (hα : 0 < α) (hN : 0 < N₀) :
    Tendsto (incomePath A₀ σ α N₀) atTop atTop := by
  have hAinf := knowledge_tendsto_atTop (A₀ := A₀) (α := α) (N₀ := N₀) hA hα hN
  exact (tendsto_rpow_atTop hσ).comp hAinf

/-- **Contrast (`η = 0`).** Constant population yields exponential growth of
ideas and income, both tending to `+∞`. Jones (2022), p. 3493. -/
theorem contrast_eta_zero {A₀ σ α N₀ : ℝ}
    (hA : 0 < A₀) (hσ : 0 < σ) (hα : 0 < α) (hN : 0 < N₀) :
    knowledge A₀ α N₀ 0 = A₀ ∧
      (∀ t, deriv (knowledge A₀ α N₀) t / knowledge A₀ α N₀ t =
        α * population N₀ 0 t) ∧
      incomePath A₀ σ α N₀ 0 = income0 A₀ σ ∧
      (∀ t, incomePath A₀ σ α N₀ t =
        income0 A₀ σ * exp (σ * α * N₀ * t)) ∧
      Tendsto (knowledge A₀ α N₀) atTop atTop ∧
      Tendsto (incomePath A₀ σ α N₀) atTop atTop :=
  ⟨knowledge_zero A₀ α N₀,
    fun t => by rw [knowledge_ode hA, population_const],
    incomePath_zero, fun t => incomePath_eq (t := t) hA,
    knowledge_tendsto_atTop hA hα hN,
    income_tendsto_atTop hA hσ hα hN⟩

end JonesEmptyPlanet.Contrast
