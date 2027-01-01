/-
SPDX-License-Identifier: Unlicense
-/
import AcemogluRestrepo2018.Productivity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Displacement versus reinstatement in the labour share

Acemoglu and Restrepo (2018), AER 108(6), 1488–1542, DOI 10.1257/aer.20160696.
Internal proposition and page locations were **not verified** against the AER
full text. Symmetric-productivity CES baseline only: constant `A_K, A_L > 0`,
not the general schedule `γ_L(i)/γ_K(i)`.

The labour share has the closed form
`s_L(θ) = (1 + (θ/(1-θ))^{1/σ} (A_K K /(A_L L))^p )⁻¹`
and is strictly decreasing in `θ` on `(0,1)` for every `σ > 0`, `σ ≠ 1`.
Automation raises `θ` and lowers `s_L`; reinstatement lowers `θ` and raises
`s_L`.
-/

namespace AcemogluRestrepo2018

open Real Set

/-- Odds ratio `θ / (1 - θ)` of automated to non-automated tasks. -/
noncomputable def taskOdds (θ : ℝ) : ℝ := θ / (1 - θ)

/-- Relative effective factor supply `A_K K / (A_L L)`. -/
noncomputable def effectiveRatio (K L AK AL : ℝ) : ℝ :=
  AK * K / (AL * L)

theorem labourShare_eq_kernel {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    labourShare K L AK AL σ θ =
      (1 - θ) ^ (1 / σ) * (AL * L) ^ p σ / u K L AK AL σ θ := by
  have hY := Y_pos hK hL hAK hAL hσ hθ0 hθ1
  have hYp := Y_rpow_p hK hL hAK hAL hσ hσ1 hθ0 hθ1
  have hYσ := Y_rpow_inv_sigma hK hL hAK hAL hσ hσ1 hθ0 hθ1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  unfold labourShare W
  have hLpow : L ^ (-1 / σ) * L = L ^ p σ := by
    have : -1 / σ = p σ - 1 := (p_sub_one hσ).symm
    rw [this, rpow_sub_one hL.ne']
    field_simp [hL.ne']
  have hALmul : AL ^ p σ * L ^ p σ = (AL * L) ^ p σ :=
    (mul_rpow hAL.le hL.le).symm
  calc
    Y K L AK AL σ θ ^ (1 / σ) * (1 - θ) ^ (1 / σ) * AL ^ p σ *
        L ^ (-1 / σ) * L / Y K L AK AL σ θ
        = Y K L AK AL σ θ ^ (1 / σ - 1) * (1 - θ) ^ (1 / σ) *
            (AL * L) ^ p σ := by
          rw [← hALmul]
          have : L ^ (-1 / σ) * L = L ^ p σ := hLpow
          rw [← this]
          rw [rpow_sub hY, rpow_one]
          ring
    _ = u K L AK AL σ θ ^ (1 / (σ - 1) - 1 / p σ) *
          (1 - θ) ^ (1 / σ) * (AL * L) ^ p σ := by
          have hu := u_pos hK hL hAK hAL hσ hθ0 hθ1
          have hYpow :
              Y K L AK AL σ θ ^ (1 / σ - 1) =
                u K L AK AL σ θ ^ (1 / (σ - 1) - 1 / p σ) := by
            rw [rpow_sub hY, rpow_one, hYσ]
            unfold Y
            exact (rpow_sub hu _ _).symm
          rw [hYpow]
    _ = (1 - θ) ^ (1 / σ) * (AL * L) ^ p σ / u K L AK AL σ θ := by
          have hexp : 1 / (σ - 1) - 1 / p σ = -1 := by
            rw [one_div_p hσ hσ1]
            field_simp [sub_ne_zero.mpr hσ1]
            ring
          rw [hexp, rpow_neg_one]
          ring

/-- Closed form of the labour share in odds and effective supplies. -/
theorem labour_share_eq {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    labourShare K L AK AL σ θ =
      (1 + taskOdds θ ^ (1 / σ) * effectiveRatio K L AK AL ^ p σ)⁻¹ := by
  have hu := u_pos hK hL hAK hAL hσ hθ0 hθ1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hALL : 0 < AL * L := mul_pos hAL hL
  have hden : 0 < (1 - θ) ^ (1 / σ) * (AL * L) ^ p σ :=
    mul_pos (rpow_pos_of_pos h1θ _) (rpow_pos_of_pos hALL _)
  rw [labourShare_eq_kernel hK hL hAK hAL hσ hσ1 hθ0 hθ1]
  have hratio :
      u K L AK AL σ θ /
          ((1 - θ) ^ (1 / σ) * (AL * L) ^ p σ) =
        1 + taskOdds θ ^ (1 / σ) * effectiveRatio K L AK AL ^ p σ := by
    unfold u taskOdds effectiveRatio
    have hθodds : (θ / (1 - θ)) ^ (1 / σ) =
        θ ^ (1 / σ) / (1 - θ) ^ (1 / σ) :=
      div_rpow hθ0.le h1θ.le _
    have hAKK : 0 < AK * K := mul_pos hAK hK
    have heff : (AK * K / (AL * L)) ^ p σ =
        (AK * K) ^ p σ / (AL * L) ^ p σ :=
      div_rpow hAKK.le hALL.le _
    rw [hθodds, heff]
    field_simp [hden.ne', (rpow_pos_of_pos h1θ _).ne',
      (rpow_pos_of_pos hALL _).ne']
    ring
  have hinv :
      (1 - θ) ^ (1 / σ) * (AL * L) ^ p σ / u K L AK AL σ θ =
        (u K L AK AL σ θ /
          ((1 - θ) ^ (1 / σ) * (AL * L) ^ p σ))⁻¹ := by
    field_simp [hu.ne', hden.ne']
  rw [hinv, hratio]

theorem taskOdds_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < taskOdds θ :=
  div_pos hθ0 (sub_pos.mpr hθ1)

theorem taskOdds_strictMonoOn :
    StrictMonoOn taskOdds (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  unfold taskOdds
  have : x * (1 - y) < y * (1 - x) := by nlinarith [hxy]
  exact (div_lt_div_iff₀ hx1 hy1).mpr this

theorem labourShare_inner_strictMono {K L AK AL σ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) :
    StrictMonoOn
      (fun θ => 1 + taskOdds θ ^ (1 / σ) * effectiveRatio K L AK AL ^ p σ)
      (Ioo (0 : ℝ) 1) := by
  have hratio : 0 < effectiveRatio K L AK AL :=
    div_pos (mul_pos hAK hK) (mul_pos hAL hL)
  have hpow : 0 < effectiveRatio K L AK AL ^ p σ :=
    rpow_pos_of_pos hratio _
  intro x hx y hy hxy
  have hoddslt : taskOdds x < taskOdds y :=
    taskOdds_strictMonoOn hx hy hxy
  have hxodds := taskOdds_pos hx.1 hx.2
  have hyodds := taskOdds_pos hy.1 hy.2
  have hpowlt :
      taskOdds x ^ (1 / σ) < taskOdds y ^ (1 / σ) :=
    rpow_lt_rpow hxodds.le hoddslt (inv_sigma_pos hσ)
  have := mul_lt_mul_of_pos_right hpowlt hpow
  linarith

/-- The labour share is strictly decreasing in the automated task share. -/
theorem labour_share_strictAntiOn {K L AK AL σ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) :
    StrictAntiOn (fun θ => labourShare K L AK AL σ θ) (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hxeq := labour_share_eq hK hL hAK hAL hσ hσ1 hx.1 hx.2
  have hyeq := labour_share_eq hK hL hAK hAL hσ hσ1 hy.1 hy.2
  have hinner := labourShare_inner_strictMono hK hL hAK hAL hσ hx hy hxy
  have hxpos :
      0 < 1 + taskOdds x ^ (1 / σ) * effectiveRatio K L AK AL ^ p σ := by
    have : 0 ≤ taskOdds x ^ (1 / σ) * effectiveRatio K L AK AL ^ p σ :=
      mul_nonneg (rpow_nonneg (taskOdds_pos hx.1 hx.2).le _)
        (rpow_nonneg (div_pos (mul_pos hAK hK) (mul_pos hAL hL)).le _)
    linarith
  have hypos :
      0 < 1 + taskOdds y ^ (1 / σ) * effectiveRatio K L AK AL ^ p σ := by
    have : 0 ≤ taskOdds y ^ (1 / σ) * effectiveRatio K L AK AL ^ p σ :=
      mul_nonneg (rpow_nonneg (taskOdds_pos hy.1 hy.2).le _)
        (rpow_nonneg (div_pos (mul_pos hAK hK) (mul_pos hAL hL)).le _)
    linarith
  change labourShare K L AK AL σ y < labourShare K L AK AL σ x
  rw [hxeq, hyeq]
  exact (inv_lt_inv₀ hypos hxpos).mpr hinner

/-- Automation (`I` increasing, `N` fixed) strictly lowers the labour share. -/
theorem automation_lowers_labour_share {K L AK AL σ N I1 I2 : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1)
    (hI1 : N - 1 < I1) (hI2 : I2 < N) (hinc : I1 < I2) :
    labourShare K L AK AL σ (automatedShare N I2) <
      labourShare K L AK AL σ (automatedShare N I1) := by
  have hθ1 := automatedShare_mem (N := N) (I := I1) hI1 (lt_trans hinc hI2)
  have hθ2 := automatedShare_mem (N := N) (I := I2) (lt_trans hI1 hinc) hI2
  have hshare : automatedShare N I1 < automatedShare N I2 := by
    unfold automatedShare; linarith
  exact labour_share_strictAntiOn hK hL hAK hAL hσ hσ1 hθ1 hθ2 hshare

/-- Reinstatement (`N` increasing, `I` fixed) strictly raises the labour share. -/
theorem reinstatement_raises_labour_share {K L AK AL σ I N1 N2 : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1)
    (hN1 : N1 - 1 < I) (hN2 : I < N2) (hinc : N1 < N2)
    (hI_N1 : I < N1) (hI_N2 : N2 - 1 < I) :
    labourShare K L AK AL σ (automatedShare N1 I) <
      labourShare K L AK AL σ (automatedShare N2 I) := by
  have hθ1 := automatedShare_mem hN1 hI_N1
  have hθ2 := automatedShare_mem hI_N2 hN2
  have hshare : automatedShare N2 I < automatedShare N1 I := by
    unfold automatedShare; linarith
  exact labour_share_strictAntiOn hK hL hAK hAL hσ hσ1 hθ2 hθ1 hshare

theorem hasDerivAt_taskOdds {θ : ℝ} (hθ1 : θ < 1) :
    HasDerivAt taskOdds (1 / (1 - θ) ^ 2) θ := by
  have h1θ : 1 - θ ≠ 0 := (sub_pos.mpr hθ1).ne'
  have hnum : HasDerivAt (fun θ' : ℝ => θ') 1 θ := hasDerivAt_id θ
  have hden : HasDerivAt (fun θ' : ℝ => 1 - θ') (-1) θ :=
    (hasDerivAt_id θ).const_sub 1
  convert! hnum.div hden h1θ using 1
  field_simp [h1θ]
  ring

theorem hasDerivAt_labourShare {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    HasDerivAt (fun θ' => labourShare K L AK AL σ θ')
      (-(taskOdds θ ^ (1 / σ - 1) * (1 / σ) * (1 / (1 - θ) ^ 2) *
          effectiveRatio K L AK AL ^ p σ) /
        (1 + taskOdds θ ^ (1 / σ) * effectiveRatio K L AK AL ^ p σ) ^ 2)
      θ := by
  have hodds := taskOdds_pos hθ0 hθ1
  have hratio : 0 < effectiveRatio K L AK AL :=
    div_pos (mul_pos hAK hK) (mul_pos hAL hL)
  have hinner :
      HasDerivAt
        (fun θ' => 1 + taskOdds θ' ^ (1 / σ) *
          effectiveRatio K L AK AL ^ p σ)
        (taskOdds θ ^ (1 / σ - 1) * (1 / σ) * (1 / (1 - θ) ^ 2) *
          effectiveRatio K L AK AL ^ p σ) θ := by
    have hpow : HasDerivAt (fun θ' => taskOdds θ' ^ (1 / σ))
        (taskOdds θ ^ (1 / σ - 1) * (1 / σ) * (1 / (1 - θ) ^ 2)) θ := by
      have h := (hasDerivAt_taskOdds hθ1).rpow_const (p := 1 / σ)
        (Or.inl hodds.ne')
      convert! h using 1
      ring
    have := (hpow.mul_const (effectiveRatio K L AK AL ^ p σ)).const_add 1
    convert! this using 1
  have hpos :
      1 + taskOdds θ ^ (1 / σ) * effectiveRatio K L AK AL ^ p σ ≠ 0 := by
    have : 0 ≤ taskOdds θ ^ (1 / σ) * effectiveRatio K L AK AL ^ p σ :=
      mul_nonneg (rpow_nonneg hodds.le _) (rpow_nonneg hratio.le _)
    linarith
  have hinv := hinner.inv hpos
  have heq :
      (fun θ' => labourShare K L AK AL σ θ') =ᶠ[nhds θ]
        fun θ' =>
          (1 + taskOdds θ' ^ (1 / σ) *
            effectiveRatio K L AK AL ^ p σ)⁻¹ := by
    have hnhds : Ioo (0 : ℝ) 1 ∈ nhds θ :=
      isOpen_Ioo.mem_nhds ⟨hθ0, hθ1⟩
    filter_upwards [hnhds] with θ' hθ'
    exact labour_share_eq hK hL hAK hAL hσ hσ1 hθ'.1 hθ'.2
  exact hinv.congr_of_eventuallyEq heq

theorem labour_share_deriv_neg {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    deriv (fun θ' => labourShare K L AK AL σ θ') θ < 0 := by
  have h := hasDerivAt_labourShare hK hL hAK hAL hσ hσ1 hθ0 hθ1
  rw [h.deriv]
  have hodds := taskOdds_pos hθ0 hθ1
  have hratio : 0 < effectiveRatio K L AK AL :=
    div_pos (mul_pos hAK hK) (mul_pos hAL hL)
  have hnum :
      0 < taskOdds θ ^ (1 / σ - 1) * (1 / σ) * (1 / (1 - θ) ^ 2) *
        effectiveRatio K L AK AL ^ p σ := by
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    exact mul_pos (mul_pos (mul_pos (rpow_pos_of_pos hodds _)
      (inv_sigma_pos hσ)) (one_div_pos.mpr (sq_pos_of_pos h1θ)))
      (rpow_pos_of_pos hratio _)
  have hden :
      0 < (1 + taskOdds θ ^ (1 / σ) *
        effectiveRatio K L AK AL ^ p σ) ^ 2 :=
    sq_pos_of_pos (by
      have : 0 ≤ taskOdds θ ^ (1 / σ) *
          effectiveRatio K L AK AL ^ p σ :=
        mul_nonneg (rpow_nonneg hodds.le _) (rpow_nonneg hratio.le _)
      linarith)
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hden

end AcemogluRestrepo2018
