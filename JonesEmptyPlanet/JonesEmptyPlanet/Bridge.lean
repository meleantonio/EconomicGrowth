/-
SPDX-License-Identifier: Unlicense
-/
import JonesEmptyPlanet.Result1
import JonesEmptyPlanet.Result2
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bridge from semi-endogenous to endogenous growth

When `λ = 1` and `β → 0⁺`, the Result 2 ideas path and Empty Planet limit
converge to the corresponding Result 1 objects. This is the continuous
passage from the semi-endogenous closed form to the endogenous closed form.
-/

namespace JonesEmptyPlanet.Bridge

open Filter Real Topology
open JonesEmptyPlanet

/-- Result 2 initial ideas growth at `λ = 1`, as a function of `β`. -/
noncomputable def gA0Beta (α N₀ A₀ β : ℝ) : ℝ :=
  Result2.gA0 α N₀ 1 A₀ β

/-- Result 2 ideas path at `λ = 1`. -/
noncomputable def knowledgeBeta (A₀ α N₀ β η t : ℝ) : ℝ :=
  Result2.knowledge A₀ α N₀ 1 β η t

/-- Result 2 Empty Planet ideas limit at `λ = 1`. -/
noncomputable def knowledgeStarBeta (A₀ α N₀ β η : ℝ) : ℝ :=
  Result2.knowledgeStar A₀ α N₀ 1 β η

theorem tendsto_rpow_neg_nhdsGT_zero {A₀ : ℝ} (hA : 0 < A₀) :
    Tendsto (fun β : ℝ => A₀ ^ (-β)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hcont : Continuous fun β : ℝ => A₀ ^ (-β) :=
    (continuous_const_rpow (ne_of_gt hA)).comp continuous_neg
  have h0 : Tendsto (fun β : ℝ => A₀ ^ (-β)) (𝓝 (0 : ℝ)) (𝓝 (A₀ ^ (-(0 : ℝ)))) :=
    hcont.tendsto 0
  have h1 : A₀ ^ (-(0 : ℝ)) = 1 := by simp
  exact (h1 ▸ h0).mono_left nhdsWithin_le_nhds

theorem tendsto_gA0Beta {α N₀ A₀ : ℝ} (hA : 0 < A₀) :
    Tendsto (gA0Beta α N₀ A₀) (𝓝[>] (0 : ℝ)) (𝓝 (Result1.gA0 α N₀)) := by
  have hpow := tendsto_rpow_neg_nhdsGT_zero hA
  have hmul : Tendsto (fun β : ℝ => α * N₀ * A₀ ^ (-β)) (𝓝[>] (0 : ℝ))
      (𝓝 (α * N₀ * 1)) :=
    (hpow.const_mul (α * N₀))
  have hfun : gA0Beta α N₀ A₀ = fun β => α * N₀ * A₀ ^ (-β) := by
    funext β
    simp [gA0Beta, Result2.gA0, rpow_one]
  simpa [hfun, Result1.gA0] using hmul

/-- `(1 + β c(β))^(1/β) → exp c₀` as `β → 0⁺` when `c(β) → c₀`. -/
theorem tendsto_one_add_mul_rpow {c : ℝ → ℝ} {c0 : ℝ}
    (hc : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 c0)) :
    Tendsto (fun β : ℝ => (1 + β * c β) ^ (1 / β)) (𝓝[>] (0 : ℝ))
      (𝓝 (exp c0)) := by
  have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero
  have hcinv : Tendsto (fun x : ℝ => c x⁻¹) atTop (𝓝 c0) :=
    hc.comp hinv
  have hmul : Tendsto (fun x : ℝ => x * (c x⁻¹ / x)) atTop (𝓝 c0) := by
    refine hcinv.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    field_simp [hx]
  have hlim := Real.tendsto_one_add_rpow_exp_of_tendsto hmul
  have hβ : Tendsto (fun β : ℝ => (1 + c (β⁻¹)⁻¹ / β⁻¹) ^ β⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 (exp c0)) :=
    hlim.comp tendsto_inv_nhdsGT_zero
  refine hβ.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβpos
  have hβ0 : β ≠ 0 := ne_of_gt hβpos
  have hinvβ : (β⁻¹)⁻¹ = β := inv_inv β
  simp [hinvβ, one_div]
  field_simp [hβ0]

theorem knowledgeBeta_eq {A₀ α N₀ β η t : ℝ} (hβ : β ≠ 0) (hη : η ≠ 0) :
    knowledgeBeta A₀ α N₀ β η t =
      A₀ * (1 + β * ((gA0Beta α N₀ A₀ β / η) * (1 - exp (-η * t)))) ^
        (1 / β) := by
  have hβ0 : β ≠ 0 := hβ
  have hη0 : η ≠ 0 := hη
  unfold knowledgeBeta Result2.knowledge Result2.phi gA0Beta Result2.gA0
  congr 2
  field_simp [hβ0, hη0]

theorem tendsto_knowledgeBeta {A₀ α N₀ η t : ℝ}
    (hA : 0 < A₀) (hη : 0 < η) :
    Tendsto (fun β => knowledgeBeta A₀ α N₀ β η t) (𝓝[>] (0 : ℝ))
      (𝓝 (Result1.knowledge A₀ α N₀ η t)) := by
  let c : ℝ → ℝ := fun β =>
    (gA0Beta α N₀ A₀ β / η) * (1 - exp (-η * t))
  have hc : Tendsto c (𝓝[>] (0 : ℝ))
      (𝓝 ((Result1.gA0 α N₀ / η) * (1 - exp (-η * t)))) :=
    ((tendsto_gA0Beta (α := α) (N₀ := N₀) hA).div_const η).mul_const
      (1 - exp (-η * t))
  have hpow := tendsto_one_add_mul_rpow hc
  have hmul := hpow.const_mul A₀
  change Tendsto (fun β => knowledgeBeta A₀ α N₀ β η t) (𝓝[>] (0 : ℝ))
    (𝓝 (A₀ * exp ((Result1.gA0 α N₀ / η) * (1 - exp (-η * t)))))
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβpos
  rw [knowledgeBeta_eq (ne_of_gt hβpos) (ne_of_gt hη)]

theorem knowledgeStarBeta_eq {A₀ α N₀ β η : ℝ} (hβ : β ≠ 0) (hη : η ≠ 0) :
    knowledgeStarBeta A₀ α N₀ β η =
      A₀ * (1 + β * (gA0Beta α N₀ A₀ β / η)) ^ (1 / β) := by
  have hβ0 : β ≠ 0 := hβ
  have hη0 : η ≠ 0 := hη
  unfold knowledgeStarBeta Result2.knowledgeStar gA0Beta Result2.gA0
  congr 2
  field_simp [hβ0, hη0]

theorem tendsto_knowledgeStarBeta {A₀ α N₀ η : ℝ}
    (hA : 0 < A₀) (hη : 0 < η) :
    Tendsto (fun β => knowledgeStarBeta A₀ α N₀ β η) (𝓝[>] (0 : ℝ))
      (𝓝 (Result1.knowledgeStar A₀ α N₀ η)) := by
  let c : ℝ → ℝ := fun β => gA0Beta α N₀ A₀ β / η
  have hc : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 (Result1.gA0 α N₀ / η)) :=
    (tendsto_gA0Beta (α := α) (N₀ := N₀) hA).div_const η
  have hpow := tendsto_one_add_mul_rpow hc
  have hmul := hpow.const_mul A₀
  change Tendsto (fun β => knowledgeStarBeta A₀ α N₀ β η) (𝓝[>] (0 : ℝ))
    (𝓝 (A₀ * exp (Result1.gA0 α N₀ / η)))
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβpos
  rw [knowledgeStarBeta_eq (ne_of_gt hβpos) (ne_of_gt hη)]

/-- **Bridge (`λ = 1`, `β → 0⁺`).** Result 2 ideas and Empty Planet limit
converge to the Result 1 objects. -/
theorem beta_to_zero {A₀ α N₀ η t : ℝ}
    (hA : 0 < A₀) (hη : 0 < η) :
    Tendsto (fun β => knowledgeBeta A₀ α N₀ β η t) (𝓝[>] (0 : ℝ))
        (𝓝 (Result1.knowledge A₀ α N₀ η t)) ∧
      Tendsto (fun β => knowledgeStarBeta A₀ α N₀ β η) (𝓝[>] (0 : ℝ))
        (𝓝 (Result1.knowledgeStar A₀ α N₀ η)) :=
  ⟨tendsto_knowledgeBeta hA hη, tendsto_knowledgeStarBeta hA hη⟩

end JonesEmptyPlanet.Bridge
