/-
SPDX-License-Identifier: Unlicense
-/
import AcemogluRestrepo2018.Adoption
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Productivity effect of automation

Acemoglu and Restrepo (2018), AER 108(6), 1488–1542, DOI 10.1257/aer.20160696.
Internal proposition and page locations were **not verified** against the AER
full text. Symmetric-productivity CES baseline only: constant `A_K, A_L > 0`,
not the general schedule `γ_L(i)/γ_K(i)`.

`d log Y / dθ = (1/(σ-1)) ((y_K)^p - (y_L)^p) / u`, and this derivative is
positive if and only if `θ < θ*`, for both `σ > 1` and `0 < σ < 1`.
-/

namespace AcemogluRestrepo2018

open Real

theorem yK_rpow_eq {K AK σ θ : ℝ}
    (hK : 0 < K) (hAK : 0 < AK) (hσ : 0 < σ) (hθ : 0 < θ) :
    yK AK K θ ^ p σ = θ ^ (1 / σ - 1) * (AK * K) ^ p σ := by
  have hAKK : 0 < AK * K := mul_pos hAK hK
  unfold yK
  rw [div_rpow hAKK.le hθ.le, one_div_sigma_sub_one hσ, rpow_neg hθ.le]
  ring

theorem yL_rpow_eq {L AL σ θ : ℝ}
    (hL : 0 < L) (hAL : 0 < AL) (hσ : 0 < σ) (hθ1 : θ < 1) :
    yL AL L θ ^ p σ = (1 - θ) ^ (1 / σ - 1) * (AL * L) ^ p σ := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hALL : 0 < AL * L := mul_pos hAL hL
  unfold yL
  rw [div_rpow hALL.le h1θ.le, one_div_sigma_sub_one hσ, rpow_neg h1θ.le]
  ring

theorem hasDerivAt_u_theta {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    HasDerivAt (fun θ' => u K L AK AL σ θ')
      ((1 / σ) * (yK AK K θ ^ p σ - yL AL L θ ^ p σ)) θ := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hθpow : HasDerivAt (fun θ' : ℝ => θ' ^ (1 / σ))
      ((1 / σ) * θ ^ (1 / σ - 1)) θ := by
    have h := (hasDerivAt_id θ).rpow_const (p := 1 / σ) (Or.inl hθ0.ne')
    simpa using h
  have h1θpow : HasDerivAt (fun θ' : ℝ => (1 - θ') ^ (1 / σ))
      ((1 / σ) * (1 - θ) ^ (1 / σ - 1) * (-1)) θ := by
    have hinner : HasDerivAt (fun θ' : ℝ => 1 - θ') (-1) θ :=
      (hasDerivAt_id θ).const_sub 1
    have h := hinner.rpow_const (p := 1 / σ) (Or.inl h1θ.ne')
    convert! h using 1
    ring
  have hKterm := hθpow.mul_const ((AK * K) ^ p σ)
  have hLterm := h1θpow.mul_const ((AL * L) ^ p σ)
  convert! hKterm.add hLterm using 1
  rw [yK_rpow_eq hK hAK hσ hθ0, yL_rpow_eq hL hAL hσ hθ1]
  ring

theorem hasDerivAt_Y_theta {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    HasDerivAt (fun θ' => Y K L AK AL σ θ')
      (Y K L AK AL σ θ *
        ((1 / (σ - 1)) * (yK AK K θ ^ p σ - yL AL L θ ^ p σ) /
          u K L AK AL σ θ)) θ := by
  have hu := u_pos hK hL hAK hAL hσ hθ0 hθ1
  have hp0 := p_ne_zero hσ hσ1
  have hout :=
    (hasDerivAt_u_theta hK hL hAK hAL hσ hθ0 hθ1).rpow_const
      (p := 1 / p σ) (Or.inl hu.ne')
  convert! hout using 1
  have hY : Y K L AK AL σ θ = u K L AK AL σ θ ^ (1 / p σ) := rfl
  have hpow :
      u K L AK AL σ θ ^ (1 / p σ - 1) =
        Y K L AK AL σ θ / u K L AK AL σ θ := by
    rw [hY, rpow_sub hu, rpow_one]
  have hscale : (1 / p σ) * (1 / σ) = 1 / (σ - 1) := by
    rw [one_div_p hσ hσ1]
    field_simp [ne_of_gt hσ, sub_ne_zero.mpr hσ1]
  have hpσ : σ * p σ = σ - 1 := by
    rw [mul_comm, p_mul_sigma hσ]
  rw [hpow]
  field_simp [hu.ne', hp0]
  ring_nf
  have hKterm :
      Y K L AK AL σ θ * σ * yK AK K θ ^ p σ * p σ =
        Y K L AK AL σ θ * yK AK K θ ^ p σ * (σ * p σ) := by ring
  have hLterm :
      Y K L AK AL σ θ * σ * yL AL L θ ^ p σ * p σ =
        Y K L AK AL σ θ * yL AL L θ ^ p σ * (σ * p σ) := by ring
  rw [hKterm, hLterm, hpσ]
  ring

theorem hasDerivAt_log_Y {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    HasDerivAt (fun θ' => log (Y K L AK AL σ θ'))
      ((1 / (σ - 1)) * (yK AK K θ ^ p σ - yL AL L θ ^ p σ) /
        u K L AK AL σ θ) θ := by
  have hY := Y_pos hK hL hAK hAL hσ hθ0 hθ1
  have h := (hasDerivAt_Y_theta hK hL hAK hAL hσ hσ1 hθ0 hθ1).log hY.ne'
  convert! h using 1
  field_simp [hY.ne']

/-- Productivity effect: the log-output derivative identity. -/
theorem productivity_effect_log_deriv {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    deriv (fun θ' => log (Y K L AK AL σ θ')) θ =
      (1 / (σ - 1)) * ((yK AK K θ) ^ p σ - (yL AL L θ) ^ p σ) /
        u K L AK AL σ θ :=
  (hasDerivAt_log_Y hK hL hAK hAL hσ hσ1 hθ0 hθ1).deriv

theorem yK_rpow_gt_yL_iff {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (0 < (1 / (σ - 1)) * (yK AK K θ ^ p σ - yL AL L θ ^ p σ)) ↔
      θ < thetaStar K L AK AL := by
  have hyK := yK_pos hAK hK hθ0
  have hyL := yL_pos hAL hL hθ1
  have hy := yK_gt_yL_iff hK hL hAK hAL hθ0 hθ1
  rcases lt_or_gt_of_ne hσ1 with hlt | hgt
  · -- 0 < σ < 1: p < 0 and 1/(σ-1) < 0
    have hpneg : p σ < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr hlt) hσ
    have hden : σ - 1 < 0 := sub_neg.mpr hlt
    constructor
    · intro h
      have hdiff : yK AK K θ ^ p σ - yL AL L θ ^ p σ < 0 := by
        have : 1 / (σ - 1) < 0 := one_div_neg.mpr hden
        nlinarith
      have hygt : yL AL L θ < yK AK K θ :=
        (rpow_lt_rpow_iff_of_neg hyK hyL hpneg).mp (sub_neg.mp hdiff)
      exact hy.mp hygt
    · intro hθ
      have hygt : yK AK K θ > yL AL L θ := hy.mpr hθ
      have hpow : yK AK K θ ^ p σ < yL AL L θ ^ p σ :=
        (rpow_lt_rpow_iff_of_neg hyK hyL hpneg).mpr hygt
      have hdiff : yK AK K θ ^ p σ - yL AL L θ ^ p σ < 0 :=
        sub_neg.mpr hpow
      have hscale : 1 / (σ - 1) < 0 := one_div_neg.mpr hden
      exact mul_pos_of_neg_of_neg hscale hdiff
  · -- σ > 1: p > 0 and 1/(σ-1) > 0
    have hppos : 0 < p σ :=
      div_pos (sub_pos.mpr hgt) hσ
    have hden : 0 < σ - 1 := sub_pos.mpr hgt
    constructor
    · intro h
      have hdiff : 0 < yK AK K θ ^ p σ - yL AL L θ ^ p σ := by
        have : 0 < 1 / (σ - 1) := one_div_pos.mpr hden
        nlinarith
      have hygt : yL AL L θ < yK AK K θ :=
        (rpow_lt_rpow_iff hyL.le hyK.le hppos).mp (sub_pos.mp hdiff)
      exact hy.mp hygt
    · intro hθ
      have hygt : yK AK K θ > yL AL L θ := hy.mpr hθ
      have hpow : yL AL L θ ^ p σ < yK AK K θ ^ p σ :=
        (rpow_lt_rpow_iff hyL.le hyK.le hppos).mpr hygt
      have hdiff : 0 < yK AK K θ ^ p σ - yL AL L θ ^ p σ :=
        sub_pos.mpr hpow
      exact mul_pos (one_div_pos.mpr hden) hdiff

/-- The productivity derivative is positive if and only if `θ < θ*`. -/
theorem productivity_effect_pos_iff {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < deriv (fun θ' => log (Y K L AK AL σ θ')) θ ↔
      θ < thetaStar K L AK AL := by
  have hu := u_pos hK hL hAK hAL hσ hθ0 hθ1
  rw [productivity_effect_log_deriv hK hL hAK hAL hσ hσ1 hθ0 hθ1]
  have hiff := yK_rpow_gt_yL_iff hK hL hAK hAL hσ hσ1 hθ0 hθ1
  constructor
  · intro h
    have : 0 < (1 / (σ - 1)) *
        (yK AK K θ ^ p σ - yL AL L θ ^ p σ) :=
      (div_pos_iff_of_pos_right hu).mp h
    exact hiff.mp this
  · intro hθ
    have hnum := hiff.mpr hθ
    exact div_pos hnum hu

theorem productivity_effect_Y_pos_iff {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < deriv (fun θ' => Y K L AK AL σ θ') θ ↔
      θ < thetaStar K L AK AL := by
  have hY := Y_pos hK hL hAK hAL hσ hθ0 hθ1
  have hlog := productivity_effect_pos_iff hK hL hAK hAL hσ hσ1 hθ0 hθ1
  have hderY := (hasDerivAt_Y_theta hK hL hAK hAL hσ hσ1 hθ0 hθ1).deriv
  have hderlog := (hasDerivAt_log_Y hK hL hAK hAL hσ hσ1 hθ0 hθ1).deriv
  constructor
  · intro h
    have : 0 < deriv (fun θ' => log (Y K L AK AL σ θ')) θ := by
      rw [hderY] at h
      rw [hderlog]
      exact (mul_pos_iff_of_pos_left hY).mp h
    exact hlog.mp this
  · intro hθ
    have hlogpos := hlog.mpr hθ
    rw [hderlog] at hlogpos
    rw [hderY]
    exact mul_pos hY hlogpos

end AcemogluRestrepo2018
