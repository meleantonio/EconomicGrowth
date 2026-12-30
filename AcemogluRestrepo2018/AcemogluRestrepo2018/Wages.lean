/-
SPDX-License-Identifier: Unlicense
-/
import AcemogluRestrepo2018.LabourShare
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wage decomposition and wage-reducing automation

Acemoglu and Restrepo (2018), AER 108(6), 1488–1542, DOI 10.1257/aer.20160696.
Internal proposition and page locations were **not verified** against the AER
full text. Symmetric-productivity CES baseline only: constant `A_K, A_L > 0`,
not the general schedule `γ_L(i)/γ_K(i)`.

The wage satisfies
`d log W / dθ = (1/σ) d log Y / dθ - 1/(σ(1-θ))`
and the closed form in `(y_K)^p` and `(y_L)^p`. There is a left neighbourhood
of `θ*` on which automation raises output, lowers the labour share, and lowers
the wage. When `σ > 1`, the same signs hold on `[1/σ, θ*)`.
-/

namespace AcemogluRestrepo2018

open Real Set Filter Topology

theorem hasDerivAt_W_theta {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    HasDerivAt (fun θ' => W K L AK AL σ θ')
      (W K L AK AL σ θ *
        ((1 / σ) * deriv (fun θ' => log (Y K L AK AL σ θ')) θ -
          1 / (σ * (1 - θ)))) θ := by
  have hY := Y_pos hK hL hAK hAL hσ hθ0 hθ1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hYpow : HasDerivAt (fun θ' => Y K L AK AL σ θ' ^ (1 / σ))
      (Y K L AK AL σ θ ^ (1 / σ - 1) * (1 / σ) *
        deriv (fun θ' => Y K L AK AL σ θ') θ) θ := by
    have h :=
      (hasDerivAt_Y_theta hK hL hAK hAL hσ hσ1 hθ0 hθ1).rpow_const
        (p := 1 / σ) (Or.inl hY.ne')
    convert! h using 1
    rw [(hasDerivAt_Y_theta hK hL hAK hAL hσ hσ1 hθ0 hθ1).deriv]
    ring
  have h1θpow : HasDerivAt (fun θ' : ℝ => (1 - θ') ^ (1 / σ))
      ((1 / σ) * (1 - θ) ^ (1 / σ - 1) * (-1)) θ := by
    have hinner : HasDerivAt (fun θ' : ℝ => 1 - θ') (-1) θ :=
      (hasDerivAt_id θ).const_sub 1
    have h := hinner.rpow_const (p := 1 / σ) (Or.inl h1θ.ne')
    convert! h using 1
    ring
  have hprod :=
    (hYpow.mul h1θpow).mul_const (AL ^ p σ * L ^ (-1 / σ))
  convert! hprod using 1
  · funext θ'
    simp [W, Pi.mul_apply]
    ring
  · have hlog :
        deriv (fun θ' => log (Y K L AK AL σ θ')) θ =
          deriv (fun θ' => Y K L AK AL σ θ') θ /
            Y K L AK AL σ θ := by
      rw [(hasDerivAt_log_Y hK hL hAK hAL hσ hσ1 hθ0 hθ1).deriv,
        (hasDerivAt_Y_theta hK hL hAK hAL hσ hσ1 hθ0 hθ1).deriv]
      field_simp [hY.ne']
    have hYpow_eq :
        Y K L AK AL σ θ ^ (1 / σ - 1) =
          Y K L AK AL σ θ ^ (1 / σ) / Y K L AK AL σ θ := by
      rw [rpow_sub hY, rpow_one]
    have hθpow_eq :
        (1 - θ) ^ (1 / σ - 1) = (1 - θ) ^ (1 / σ) / (1 - θ) := by
      rw [rpow_sub h1θ, rpow_one]
    unfold W
    rw [hlog, hYpow_eq, hθpow_eq]
    field_simp [hY.ne', h1θ.ne', ne_of_gt hσ]
    ring

theorem hasDerivAt_log_W {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    HasDerivAt (fun θ' => log (W K L AK AL σ θ'))
      ((1 / σ) * deriv (fun θ' => log (Y K L AK AL σ θ')) θ -
        1 / (σ * (1 - θ))) θ := by
  have hW := W_pos hK hL hAK hAL hσ hθ0 hθ1
  have h := (hasDerivAt_W_theta hK hL hAK hAL hσ hσ1 hθ0 hθ1).log hW.ne'
  convert! h using 1
  field_simp [hW.ne']

/-- Wage decomposition, first identity. -/
theorem wage_log_deriv_decomp {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    deriv (fun θ' => log (W K L AK AL σ θ')) θ =
      (1 / σ) * deriv (fun θ' => log (Y K L AK AL σ θ')) θ -
        1 / (σ * (1 - θ)) :=
  (hasDerivAt_log_W hK hL hAK hAL hσ hσ1 hθ0 hθ1).deriv

theorem wage_log_deriv_closed_eq {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (1 / σ) * ((1 / (σ - 1)) *
        ((yK AK K θ) ^ p σ - (yL AL L θ) ^ p σ) /
          u K L AK AL σ θ) -
      1 / (σ * (1 - θ)) =
      (1 / (σ * (σ - 1) * u K L AK AL σ θ)) *
        (((1 - σ * θ) / (1 - θ)) * (yK AK K θ) ^ p σ -
          σ * (yL AL L θ) ^ p σ) := by
  have hu := u_pos hK hL hAK hAL hσ hθ0 hθ1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hsum := u_eq_task_sum hK hL hAK hAL hσ hθ0 hθ1
  field_simp [ne_of_gt hσ, sub_ne_zero.mpr hσ1, hu.ne', h1θ.ne']
  rw [hsum]
  ring

/-- Wage decomposition, closed form. -/
theorem wage_log_deriv_closed {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    deriv (fun θ' => log (W K L AK AL σ θ')) θ =
      (1 / (σ * (σ - 1) * u K L AK AL σ θ)) *
        (((1 - σ * θ) / (1 - θ)) * (yK AK K θ) ^ p σ -
          σ * (yL AL L θ) ^ p σ) := by
  rw [wage_log_deriv_decomp hK hL hAK hAL hσ hσ1 hθ0 hθ1,
    productivity_effect_log_deriv hK hL hAK hAL hσ hσ1 hθ0 hθ1]
  exact wage_log_deriv_closed_eq hK hL hAK hAL hσ hσ1 hθ0 hθ1

theorem continuousAt_log_W_deriv_kernel {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ContinuousAt
      (fun θ' =>
        (1 / σ) *
            ((1 / (σ - 1)) *
              ((yK AK K θ') ^ p σ - (yL AL L θ') ^ p σ) /
                u K L AK AL σ θ') -
          1 / (σ * (1 - θ'))) θ := by
  have h1θ : 1 - θ ≠ 0 := (sub_pos.mpr hθ1).ne'
  have hyK : ContinuousAt (fun θ' => yK AK K θ') θ := by
    unfold yK
    exact continuousAt_const.div continuousAt_id hθ0.ne'
  have hyL : ContinuousAt (fun θ' => yL AL L θ') θ := by
    unfold yL
    exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) h1θ
  have hu : ContinuousAt (fun θ' => u K L AK AL σ θ') θ := by
    unfold u
    have hθ : ContinuousAt (fun θ' : ℝ => θ' ^ (1 / σ)) θ :=
      (continuous_rpow_const (inv_sigma_pos hσ).le).continuousAt
    have h1 : ContinuousAt (fun θ' : ℝ => (1 - θ') ^ (1 / σ)) θ :=
      ((continuous_const.sub continuous_id).rpow_const
        (fun _ => Or.inr (inv_sigma_pos hσ).le)).continuousAt
    exact (hθ.mul continuousAt_const).add (h1.mul continuousAt_const)
  have hyKp : ContinuousAt (fun θ' => yK AK K θ' ^ p σ) θ :=
    (hyK.rpow continuousAt_const (Or.inl (yK_pos hAK hK hθ0).ne'))
  have hyLp : ContinuousAt (fun θ' => yL AL L θ' ^ p σ) θ :=
    (hyL.rpow continuousAt_const (Or.inl (yL_pos hAL hL hθ1).ne'))
  have hu0 : u K L AK AL σ θ ≠ 0 :=
    (u_pos hK hL hAK hAL hσ hθ0 hθ1).ne'
  have hden : σ * (1 - θ) ≠ 0 :=
    mul_ne_zero (ne_of_gt hσ) h1θ
  exact ((continuousAt_const.mul
      ((continuousAt_const.mul (hyKp.sub hyLp)).div hu hu0)).sub
    (continuousAt_const.div
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
      hden))

theorem wage_log_deriv_at_thetaStar {K L AK AL σ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) :
    deriv (fun θ' => log (W K L AK AL σ θ')) (thetaStar K L AK AL) =
      -1 / (σ * (1 - thetaStar K L AK AL)) := by
  have hθ := thetaStar_mem hK hL hAK hAL
  have hyeq := (yK_eq_yL_iff hK hL hAK hAL hθ.1 hθ.2).mpr rfl
  rw [wage_log_deriv_decomp hK hL hAK hAL hσ hσ1 hθ.1 hθ.2,
    productivity_effect_log_deriv hK hL hAK hAL hσ hσ1 hθ.1 hθ.2, hyeq]
  ring

theorem wage_deriv_neg_of_log {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hlog : deriv (fun θ' => log (W K L AK AL σ θ')) θ < 0) :
    deriv (fun θ' => W K L AK AL σ θ') θ < 0 := by
  have hW := W_pos hK hL hAK hAL hσ hθ0 hθ1
  have hder := (hasDerivAt_W_theta hK hL hAK hAL hσ hσ1 hθ0 hθ1).deriv
  have hlog' := (hasDerivAt_log_W hK hL hAK hAL hσ hσ1 hθ0 hθ1).deriv
  rw [hder]
  have hfac :
      (1 / σ) * deriv (fun θ' => log (Y K L AK AL σ θ')) θ -
        1 / (σ * (1 - θ)) < 0 := by
    rwa [← hlog']
  exact mul_neg_of_pos_of_neg hW hfac

/-- There exists `θ̄ ∈ (0, θ*)` such that on `(θ̄, θ*)` automation raises
output, lowers the labour share, and lowers the wage. -/
theorem exists_wage_reducing_automation {K L AK AL σ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) :
    ∃ θbar, 0 < θbar ∧ θbar < thetaStar K L AK AL ∧
      ∀ θ, θbar < θ → θ < thetaStar K L AK AL →
        0 < deriv (fun θ' => Y K L AK AL σ θ') θ ∧
          deriv (fun θ' => labourShare K L AK AL σ θ') θ < 0 ∧
          deriv (fun θ' => W K L AK AL σ θ') θ < 0 := by
  have hstar := thetaStar_mem hK hL hAK hAL
  let f : ℝ → ℝ := fun θ' =>
    (1 / σ) *
        ((1 / (σ - 1)) *
          ((yK AK K θ') ^ p σ - (yL AL L θ') ^ p σ) /
            u K L AK AL σ θ') -
      1 / (σ * (1 - θ'))
  have hfstar : f (thetaStar K L AK AL) < 0 := by
    have hθ := hstar
    have hyeq := (yK_eq_yL_iff hK hL hAK hAL hθ.1 hθ.2).mpr rfl
    have h1θ : 0 < 1 - thetaStar K L AK AL := sub_pos.mpr hθ.2
    have hf :
        f (thetaStar K L AK AL) =
          -(1 / (σ * (1 - thetaStar K L AK AL))) := by
      simp [f, hyeq]
    rw [hf]
    exact neg_neg_of_pos (div_pos zero_lt_one (mul_pos hσ h1θ))
  have hcont : ContinuousAt f (thetaStar K L AK AL) :=
    continuousAt_log_W_deriv_kernel hK hL hAK hAL hσ hstar.1 hstar.2
  have hε : 0 < -f (thetaStar K L AK AL) / 2 :=
    half_pos (neg_pos.mpr hfstar)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp hcont _ hε
  let θbar :=
    thetaStar K L AK AL -
      min (thetaStar K L AK AL / 2) (δ / 2)
  have hθbar0 : 0 < θbar := by
    have hmin : min (thetaStar K L AK AL / 2) (δ / 2) ≤
        thetaStar K L AK AL / 2 := min_le_left _ _
    have : thetaStar K L AK AL / 2 ≤ θbar := by
      unfold θbar
      linarith
    linarith [hstar.1]
  have hθbarstar : θbar < thetaStar K L AK AL := by
    have hminpos : 0 < min (thetaStar K L AK AL / 2) (δ / 2) :=
      lt_min (half_pos hstar.1) (half_pos hδ)
    unfold θbar
    linarith
  refine ⟨θbar, hθbar0, hθbarstar, ?_⟩
  intro θ hθbar hθstar
  have hθ0 : 0 < θ := lt_trans hθbar0 hθbar
  have hθ1 : θ < 1 := lt_trans hθstar hstar.2
  have hdist : dist θ (thetaStar K L AK AL) < δ := by
    have hle : thetaStar K L AK AL - θ ≤
        min (thetaStar K L AK AL / 2) (δ / 2) := by
      unfold θbar at hθbar
      linarith
    have hhalf : min (thetaStar K L AK AL / 2) (δ / 2) ≤ δ / 2 :=
      min_le_right _ _
    have : |θ - thetaStar K L AK AL| < δ := by
      have hpos : 0 < thetaStar K L AK AL - θ := sub_pos.mpr hθstar
      rw [abs_sub_comm, abs_of_pos hpos]
      linarith
    simpa [Real.dist_eq] using this
  have hclose := hball hdist
  have hfneg : f θ < 0 := by
    have habs : |f θ - f (thetaStar K L AK AL)| <
        -f (thetaStar K L AK AL) / 2 := hclose
    have := abs_lt.mp habs
    linarith
  have hlogW : deriv (fun θ' => log (W K L AK AL σ θ')) θ < 0 := by
    rw [wage_log_deriv_decomp hK hL hAK hAL hσ hσ1 hθ0 hθ1,
      productivity_effect_log_deriv hK hL hAK hAL hσ hσ1 hθ0 hθ1]
    simpa [f] using hfneg
  refine ⟨?_, labour_share_deriv_neg hK hL hAK hAL hσ hσ1 hθ0 hθ1, ?_⟩
  · exact (productivity_effect_Y_pos_iff hK hL hAK hAL hσ hσ1 hθ0 hθ1).mpr
      hθstar
  · exact wage_deriv_neg_of_log hK hL hAK hAL hσ hσ1 hθ0 hθ1 hlogW

/-- When `σ > 1`, every `θ ∈ [1/σ, θ*)` raises output, lowers the labour
share, and lowers the wage. -/
theorem gross_substitutes_wage_reducing_automation {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 1 < σ) (hθlo : 1 / σ ≤ θ)
    (hθstar : θ < thetaStar K L AK AL) :
    0 < deriv (fun θ' => Y K L AK AL σ θ') θ ∧
      deriv (fun θ' => labourShare K L AK AL σ θ') θ < 0 ∧
      deriv (fun θ' => W K L AK AL σ θ') θ < 0 := by
  have hσ0 : 0 < σ := lt_trans zero_lt_one hσ
  have hσ1 : σ ≠ 1 := ne_of_gt hσ
  have hstar := thetaStar_mem hK hL hAK hAL
  have hθ0 : 0 < θ :=
    lt_of_lt_of_le (one_div_pos.mpr hσ0) hθlo
  have hθ1 : θ < 1 := lt_trans hθstar hstar.2
  have hyK := yK_pos hAK hK hθ0
  have hyL := yL_pos hAL hL hθ1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hbracket :
      ((1 - σ * θ) / (1 - θ)) * yK AK K θ ^ p σ -
        σ * yL AL L θ ^ p σ < 0 := by
    have hσθ : 1 - σ * θ ≤ 0 := by
      have : 1 ≤ σ * θ := by
        have := mul_le_mul_of_nonneg_left hθlo hσ0.le
        have hmul : σ * (1 / σ) = 1 := mul_one_div_cancel (ne_of_gt hσ0)
        linarith
      linarith
    have hfrac : (1 - σ * θ) / (1 - θ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hσθ h1θ.le
    have hyKp : 0 < yK AK K θ ^ p σ := rpow_pos_of_pos hyK _
    have hyLp : 0 < yL AL L θ ^ p σ := rpow_pos_of_pos hyL _
    have hleft : ((1 - σ * θ) / (1 - θ)) * yK AK K θ ^ p σ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hfrac hyKp.le
    have hright : 0 < σ * yL AL L θ ^ p σ := mul_pos hσ0 hyLp
    linarith
  have hu := u_pos hK hL hAK hAL hσ0 hθ0 hθ1
  have hden : 0 < σ * (σ - 1) * u K L AK AL σ θ :=
    mul_pos (mul_pos hσ0 (sub_pos.mpr hσ)) hu
  have hlogW : deriv (fun θ' => log (W K L AK AL σ θ')) θ < 0 := by
    rw [wage_log_deriv_closed hK hL hAK hAL hσ0 hσ1 hθ0 hθ1]
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr hden) hbracket
  exact ⟨(productivity_effect_Y_pos_iff hK hL hAK hAL hσ0 hσ1 hθ0 hθ1).mpr
      hθstar,
    labour_share_deriv_neg hK hL hAK hAL hσ0 hσ1 hθ0 hθ1,
    wage_deriv_neg_of_log hK hL hAK hAL hσ0 hσ1 hθ0 hθ1 hlogW⟩

end AcemogluRestrepo2018
