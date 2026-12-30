/-
SPDX-License-Identifier: Unlicense
-/
import AcemogluRestrepo2018.Prices
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cost-minimising adoption

Acemoglu and Restrepo (2018), AER 108(6), 1488–1542, DOI 10.1257/aer.20160696.
Internal proposition and page locations were **not verified** against the AER
full text. Symmetric-productivity CES baseline only: constant `A_K, A_L > 0`,
not the general schedule `γ_L(i)/γ_K(i)`.

A task is cheaper to automate when `R / A_K < W / A_L`, equivalently
`y_K > y_L`, equivalently `θ < θ*`.
-/

namespace AcemogluRestrepo2018

open Real

theorem rental_div_AK {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    R K L AK AL σ θ / AK =
      Y K L AK AL σ θ ^ (1 / σ) * (θ / (AK * K)) ^ (1 / σ) := by
  have hY := Y_pos hK hL hAK hAL hσ hθ0 hθ1
  have hAKK : 0 < AK * K := mul_pos hAK hK
  have hAKp : AK ^ p σ / AK = AK ^ (p σ - 1) := by
    rw [rpow_sub_one hAK.ne']
  have hexp : p σ - 1 = -1 / σ := p_sub_one hσ
  unfold R
  calc
    Y K L AK AL σ θ ^ (1 / σ) * θ ^ (1 / σ) * AK ^ p σ * K ^ (-1 / σ) / AK
        = Y K L AK AL σ θ ^ (1 / σ) * θ ^ (1 / σ) *
            (AK ^ p σ / AK) * K ^ (-1 / σ) := by ring
    _ = Y K L AK AL σ θ ^ (1 / σ) * θ ^ (1 / σ) *
          AK ^ (-1 / σ) * K ^ (-1 / σ) := by
          rw [hAKp, hexp]
    _ = Y K L AK AL σ θ ^ (1 / σ) *
          (θ ^ (1 / σ) * (AK * K) ^ (-1 / σ)) := by
          rw [mul_rpow hAK.le hK.le]
          ring
    _ = Y K L AK AL σ θ ^ (1 / σ) * (θ / (AK * K)) ^ (1 / σ) := by
          rw [div_rpow hθ0.le hAKK.le, neg_div, rpow_neg hAKK.le]
          ring

theorem wage_div_AL {K L AK AL σ θ : ℝ}
    (_hK : 0 < K) (hL : 0 < L) (_hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (_hθ0 : 0 < θ) (hθ1 : θ < 1) :
    W K L AK AL σ θ / AL =
      Y K L AK AL σ θ ^ (1 / σ) *
        ((1 - θ) / (AL * L)) ^ (1 / σ) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hALL : 0 < AL * L := mul_pos hAL hL
  have hALp : AL ^ p σ / AL = AL ^ (p σ - 1) := by
    rw [rpow_sub_one hAL.ne']
  have hexp : p σ - 1 = -1 / σ := p_sub_one hσ
  unfold W
  calc
    Y K L AK AL σ θ ^ (1 / σ) * (1 - θ) ^ (1 / σ) * AL ^ p σ *
        L ^ (-1 / σ) / AL
        = Y K L AK AL σ θ ^ (1 / σ) * (1 - θ) ^ (1 / σ) *
            (AL ^ p σ / AL) * L ^ (-1 / σ) := by ring
    _ = Y K L AK AL σ θ ^ (1 / σ) * (1 - θ) ^ (1 / σ) *
          AL ^ (-1 / σ) * L ^ (-1 / σ) := by
          rw [hALp, hexp]
    _ = Y K L AK AL σ θ ^ (1 / σ) *
          ((1 - θ) ^ (1 / σ) * (AL * L) ^ (-1 / σ)) := by
          rw [mul_rpow hAL.le hL.le]
          ring
    _ = Y K L AK AL σ θ ^ (1 / σ) *
          ((1 - θ) / (AL * L)) ^ (1 / σ) := by
          rw [div_rpow h1θ.le hALL.le, neg_div, rpow_neg hALL.le]
          ring

theorem cost_ratio_lt_iff_unit_cost {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    R K L AK AL σ θ / AK < W K L AK AL σ θ / AL ↔
      θ / (AK * K) < (1 - θ) / (AL * L) := by
  have hY := Y_pos hK hL hAK hAL hσ hθ0 hθ1
  have hYσ : 0 < Y K L AK AL σ θ ^ (1 / σ) := rpow_pos_of_pos hY _
  have hAKK : 0 < AK * K := mul_pos hAK hK
  have hALL : 0 < AL * L := mul_pos hAL hL
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hleft : 0 ≤ θ / (AK * K) := (div_pos hθ0 hAKK).le
  have hright : 0 ≤ (1 - θ) / (AL * L) := (div_pos h1θ hALL).le
  rw [rental_div_AK hK hL hAK hAL hσ hθ0 hθ1,
    wage_div_AL hK hL hAK hAL hσ hθ0 hθ1]
  constructor
  · intro h
    have hpow :
        (θ / (AK * K)) ^ (1 / σ) < ((1 - θ) / (AL * L)) ^ (1 / σ) :=
      (mul_lt_mul_iff_of_pos_left hYσ).mp h
    exact (rpow_lt_rpow_iff hleft hright (inv_sigma_pos hσ)).mp hpow
  · intro h
    have hpow :
        (θ / (AK * K)) ^ (1 / σ) < ((1 - θ) / (AL * L)) ^ (1 / σ) :=
      (rpow_lt_rpow_iff hleft hright (inv_sigma_pos hσ)).mpr h
    exact mul_lt_mul_of_pos_left hpow hYσ

theorem unit_cost_lt_iff_yK_gt_yL {K L AK AL θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    θ / (AK * K) < (1 - θ) / (AL * L) ↔ yK AK K θ > yL AL L θ := by
  have hAKK : 0 < AK * K := mul_pos hAK hK
  have hALL : 0 < AL * L := mul_pos hAL hL
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  unfold yK yL
  constructor
  · intro h
    have hcross : θ * (AL * L) < (1 - θ) * (AK * K) :=
      (div_lt_div_iff₀ hAKK hALL).mp h
    exact (div_lt_div_iff₀ h1θ hθ0).mpr (by linarith)
  · intro h
    have hcross : AL * L * θ < AK * K * (1 - θ) :=
      (div_lt_div_iff₀ h1θ hθ0).mp h
    exact (div_lt_div_iff₀ hAKK hALL).mpr (by linarith)

/-- Cost-minimising adoption: `R/A_K < W/A_L ↔ y_K > y_L ↔ θ < θ*`. -/
theorem cost_minimising_adoption {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (_hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (R K L AK AL σ θ / AK < W K L AK AL σ θ / AL ↔
        yK AK K θ > yL AL L θ) ∧
      (yK AK K θ > yL AL L θ ↔ θ < thetaStar K L AK AL) ∧
      (R K L AK AL σ θ / AK < W K L AK AL σ θ / AL ↔
        θ < thetaStar K L AK AL) := by
  have hcost := cost_ratio_lt_iff_unit_cost hK hL hAK hAL hσ hθ0 hθ1
  have hunit := unit_cost_lt_iff_yK_gt_yL hK hL hAK hAL hθ0 hθ1
  have hy := yK_gt_yL_iff hK hL hAK hAL hθ0 hθ1
  have h1 : R K L AK AL σ θ / AK < W K L AK AL σ θ / AL ↔
      yK AK K θ > yL AL L θ := hcost.trans hunit
  exact ⟨h1, hy, h1.trans hy⟩

end AcemogluRestrepo2018
