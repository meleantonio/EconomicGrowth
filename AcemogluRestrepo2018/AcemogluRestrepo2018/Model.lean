/-
SPDX-License-Identifier: Unlicense
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Acemoglu–Restrepo (2018): symmetric-productivity CES primitives

Acemoglu, D. and P. Restrepo (2018), "The Race between Man and Machine:
Implications of Technology for Growth, Factor Shares, and Employment",
*American Economic Review* 108(6), 1488–1542, DOI 10.1257/aer.20160696.

Internal proposition and page locations were **not verified** against the AER
full text. This module formalises the **symmetric-productivity CES baseline**
with constant `A_K, A_L > 0`. It does **not** formalise the general task
comparative-advantage schedule `γ_L(i)/γ_K(i)` integral.

Fixed factor supplies `K, L > 0`, elasticity `σ > 0` with `σ ≠ 1`, and
automated task share `θ ∈ (0, 1)`. The CES exponent is `p = (σ - 1)/σ`.
-/

namespace AcemogluRestrepo2018

open Real

/-- CES exponent `p = (σ - 1)/σ`. -/
noncomputable def p (σ : ℝ) : ℝ := (σ - 1) / σ

/-- Task output when capital performs the automated tasks: `y_K(θ) = A_K K / θ`. -/
noncomputable def yK (AK K θ : ℝ) : ℝ := AK * K / θ

/-- Task output when labour performs the remaining tasks: `y_L(θ) = A_L L / (1 - θ)`. -/
noncomputable def yL (AL L θ : ℝ) : ℝ := AL * L / (1 - θ)

/-- CES kernel
`u(θ) = θ^{1/σ} (A_K K)^p + (1 - θ)^{1/σ} (A_L L)^p`. -/
noncomputable def u (K L AK AL σ θ : ℝ) : ℝ :=
  θ ^ (1 / σ) * (AK * K) ^ p σ + (1 - θ) ^ (1 / σ) * (AL * L) ^ p σ

/-- Aggregate output `Y(θ) = u(θ)^{1/p}`. -/
noncomputable def Y (K L AK AL σ θ : ℝ) : ℝ :=
  u K L AK AL σ θ ^ (1 / p σ)

/-- Competitive rental rate
`R = Y^{1/σ} θ^{1/σ} A_K^p K^{-1/σ}`. -/
noncomputable def R (K L AK AL σ θ : ℝ) : ℝ :=
  Y K L AK AL σ θ ^ (1 / σ) * θ ^ (1 / σ) * AK ^ p σ * K ^ (-1 / σ)

/-- Competitive wage
`W = Y^{1/σ} (1 - θ)^{1/σ} A_L^p L^{-1/σ}`. -/
noncomputable def W (K L AK AL σ θ : ℝ) : ℝ :=
  Y K L AK AL σ θ ^ (1 / σ) * (1 - θ) ^ (1 / σ) * AL ^ p σ * L ^ (-1 / σ)

/-- Labour share `s_L(θ) = W L / Y`. -/
noncomputable def labourShare (K L AK AL σ θ : ℝ) : ℝ :=
  W K L AK AL σ θ * L / Y K L AK AL σ θ

/-- Adoption threshold `θ* = A_K K / (A_K K + A_L L)`. -/
noncomputable def thetaStar (K L AK AL : ℝ) : ℝ :=
  AK * K / (AK * K + AL * L)

/-- Automated task share `θ = I - (N - 1)` on the unit task interval. -/
noncomputable def automatedShare (N I : ℝ) : ℝ :=
  I - (N - 1)

theorem p_mul_sigma {σ : ℝ} (hσ : 0 < σ) : p σ * σ = σ - 1 := by
  unfold p
  field_simp [ne_of_gt hσ]

theorem p_ne_zero {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) : p σ ≠ 0 := by
  unfold p
  exact div_ne_zero (sub_ne_zero.mpr hσ1) (ne_of_gt hσ)

theorem one_div_p {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) :
    1 / p σ = σ / (σ - 1) := by
  unfold p
  have hσ0 : σ ≠ 0 := ne_of_gt hσ
  have hσ1' : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
  field_simp [hσ0, hσ1']

theorem one_sub_p {σ : ℝ} (hσ : 0 < σ) : 1 - p σ = 1 / σ := by
  unfold p
  field_simp [ne_of_gt hσ]
  ring

theorem p_sub_one {σ : ℝ} (hσ : 0 < σ) : p σ - 1 = -1 / σ := by
  unfold p
  field_simp [ne_of_gt hσ]
  ring

theorem one_div_sigma_sub_one {σ : ℝ} (hσ : 0 < σ) :
    1 / σ - 1 = -p σ := by
  unfold p
  field_simp [ne_of_gt hσ]
  ring

theorem inv_sigma_pos {σ : ℝ} (hσ : 0 < σ) : 0 < 1 / σ :=
  one_div_pos.mpr hσ

theorem yK_pos {AK K θ : ℝ} (hAK : 0 < AK) (hK : 0 < K) (hθ : 0 < θ) :
    0 < yK AK K θ :=
  div_pos (mul_pos hAK hK) hθ

theorem yL_pos {AL L θ : ℝ} (hAL : 0 < AL) (hL : 0 < L) (hθ1 : θ < 1) :
    0 < yL AL L θ :=
  div_pos (mul_pos hAL hL) (sub_pos.mpr hθ1)

theorem thetaStar_pos {K L AK AL : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL) :
    0 < thetaStar K L AK AL :=
  div_pos (mul_pos hAK hK) (add_pos (mul_pos hAK hK) (mul_pos hAL hL))

theorem thetaStar_lt_one {K L AK AL : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL) :
    thetaStar K L AK AL < 1 := by
  have hden : 0 < AK * K + AL * L :=
    add_pos (mul_pos hAK hK) (mul_pos hAL hL)
  have hnum : AK * K < AK * K + AL * L :=
    lt_add_of_pos_right _ (mul_pos hAL hL)
  exact (div_lt_one hden).mpr hnum

theorem thetaStar_mem {K L AK AL : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL) :
    thetaStar K L AK AL ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨thetaStar_pos hK hL hAK hAL, thetaStar_lt_one hK hL hAK hAL⟩

theorem yK_gt_yL_iff {K L AK AL θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    yK AK K θ > yL AL L θ ↔ θ < thetaStar K L AK AL := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hden : 0 < AK * K + AL * L :=
    add_pos (mul_pos hAK hK) (mul_pos hAL hL)
  unfold yK yL thetaStar
  constructor
  · intro h
    have hcross : AL * L * θ < AK * K * (1 - θ) := by
      have := (div_lt_div_iff₀ h1θ hθ0).mp h
      linarith
    have : θ * (AK * K + AL * L) < AK * K := by
      linarith
    exact (lt_div_iff₀ hden).mpr this
  · intro h
    have hθmul : θ * (AK * K + AL * L) < AK * K :=
      (lt_div_iff₀ hden).mp h
    have hcross : AL * L * θ < AK * K * (1 - θ) := by
      linarith
    exact (div_lt_div_iff₀ h1θ hθ0).mpr (by linarith)

theorem yK_eq_yL_iff {K L AK AL θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    yK AK K θ = yL AL L θ ↔ θ = thetaStar K L AK AL := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hden : 0 < AK * K + AL * L :=
    add_pos (mul_pos hAK hK) (mul_pos hAL hL)
  unfold yK yL thetaStar
  constructor
  · intro h
    have hcross : AK * K * (1 - θ) = AL * L * θ := by
      have := (div_eq_div_iff (ne_of_gt hθ0) (ne_of_gt h1θ)).mp h
      linarith
    have : θ * (AK * K + AL * L) = AK * K := by
      linarith
    exact (eq_div_iff (ne_of_gt hden)).mpr this
  · intro h
    have hθmul : θ * (AK * K + AL * L) = AK * K :=
      (eq_div_iff (ne_of_gt hden)).mp h
    have hcross : AK * K * (1 - θ) = AL * L * θ := by
      linarith
    exact (div_eq_div_iff (ne_of_gt hθ0) (ne_of_gt h1θ)).mpr (by linarith)

theorem u_term_K {K AK σ θ : ℝ}
    (hK : 0 < K) (hAK : 0 < AK) (hσ : 0 < σ) (hθ : 0 < θ) :
    θ * yK AK K θ ^ p σ = θ ^ (1 / σ) * (AK * K) ^ p σ := by
  have hy : 0 < yK AK K θ := yK_pos hAK hK hθ
  have hAKK : 0 < AK * K := mul_pos hAK hK
  have hdiv : yK AK K θ ^ p σ = (AK * K) ^ p σ / θ ^ p σ := by
    unfold yK
    exact div_rpow hAKK.le hθ.le _
  have hθp : θ ^ p σ ≠ 0 := (rpow_pos_of_pos hθ _).ne'
  calc
    θ * yK AK K θ ^ p σ
        = θ * ((AK * K) ^ p σ / θ ^ p σ) := by rw [hdiv]
    _ = θ * (AK * K) ^ p σ / θ ^ p σ := by ring
    _ = θ ^ (1 : ℝ) * (AK * K) ^ p σ / θ ^ p σ := by rw [rpow_one]
    _ = θ ^ (1 - p σ) * (AK * K) ^ p σ := by
          rw [rpow_sub hθ, rpow_one]
          ring
    _ = θ ^ (1 / σ) * (AK * K) ^ p σ := by rw [one_sub_p hσ]

theorem u_term_L {L AL σ θ : ℝ}
    (hL : 0 < L) (hAL : 0 < AL) (hσ : 0 < σ) (hθ1 : θ < 1) :
    (1 - θ) * yL AL L θ ^ p σ =
      (1 - θ) ^ (1 / σ) * (AL * L) ^ p σ := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hy : 0 < yL AL L θ := yL_pos hAL hL hθ1
  have hALL : 0 < AL * L := mul_pos hAL hL
  have hdiv : yL AL L θ ^ p σ = (AL * L) ^ p σ / (1 - θ) ^ p σ := by
    unfold yL
    exact div_rpow hALL.le h1θ.le _
  calc
    (1 - θ) * yL AL L θ ^ p σ
        = (1 - θ) * ((AL * L) ^ p σ / (1 - θ) ^ p σ) := by rw [hdiv]
    _ = (1 - θ) * (AL * L) ^ p σ / (1 - θ) ^ p σ := by ring
    _ = (1 - θ) ^ (1 : ℝ) * (AL * L) ^ p σ / (1 - θ) ^ p σ := by
          rw [rpow_one]
    _ = (1 - θ) ^ (1 - p σ) * (AL * L) ^ p σ := by
          rw [rpow_sub h1θ, rpow_one]
          ring
    _ = (1 - θ) ^ (1 / σ) * (AL * L) ^ p σ := by rw [one_sub_p hσ]

theorem u_eq_task_sum {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    u K L AK AL σ θ =
      θ * yK AK K θ ^ p σ + (1 - θ) * yL AL L θ ^ p σ := by
  unfold u
  rw [← u_term_K hK hAK hσ hθ0, ← u_term_L hL hAL hσ hθ1]

theorem u_pos {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < u K L AK AL σ θ := by
  have _hinv : 0 < 1 / σ := inv_sigma_pos hσ
  have h1 : 0 < θ ^ (1 / σ) * (AK * K) ^ p σ :=
    mul_pos (rpow_pos_of_pos hθ0 _) (rpow_pos_of_pos (mul_pos hAK hK) _)
  have h2 : 0 < (1 - θ) ^ (1 / σ) * (AL * L) ^ p σ :=
    mul_pos (rpow_pos_of_pos (sub_pos.mpr hθ1) _)
      (rpow_pos_of_pos (mul_pos hAL hL) _)
  unfold u
  exact add_pos h1 h2

theorem Y_pos {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < Y K L AK AL σ θ :=
  rpow_pos_of_pos (u_pos hK hL hAK hAL hσ hθ0 hθ1) _

theorem Y_rpow_p {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Y K L AK AL σ θ ^ p σ = u K L AK AL σ θ := by
  have hu := u_pos hK hL hAK hAL hσ hθ0 hθ1
  unfold Y
  rw [← rpow_mul hu.le, one_div_mul_cancel (p_ne_zero hσ hσ1), rpow_one]

theorem Y_rpow_inv_sigma {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Y K L AK AL σ θ ^ (1 / σ) = u K L AK AL σ θ ^ (1 / (σ - 1)) := by
  have hu := u_pos hK hL hAK hAL hσ hθ0 hθ1
  have hpσ : p σ * σ = σ - 1 := p_mul_sigma hσ
  have hne : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
  unfold Y
  rw [← rpow_mul hu.le]
  congr 1
  rw [one_div_p hσ hσ1]
  field_simp [ne_of_gt hσ, hne]

theorem R_pos {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < R K L AK AL σ θ := by
  have hY := Y_pos hK hL hAK hAL hσ hθ0 hθ1
  unfold R
  exact mul_pos (mul_pos (mul_pos (rpow_pos_of_pos hY _)
    (rpow_pos_of_pos hθ0 _)) (rpow_pos_of_pos hAK _))
    (rpow_pos_of_pos hK _)

theorem W_pos {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < W K L AK AL σ θ := by
  have hY := Y_pos hK hL hAK hAL hσ hθ0 hθ1
  unfold W
  exact mul_pos (mul_pos (mul_pos (rpow_pos_of_pos hY _)
    (rpow_pos_of_pos (sub_pos.mpr hθ1) _)) (rpow_pos_of_pos hAL _))
    (rpow_pos_of_pos hL _)

theorem labourShare_pos {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < labourShare K L AK AL σ θ :=
  div_pos (mul_pos (W_pos hK hL hAK hAL hσ hθ0 hθ1) hL)
    (Y_pos hK hL hAK hAL hσ hθ0 hθ1)

theorem automatedShare_mem {N I : ℝ}
    (hI0 : N - 1 < I) (hI1 : I < N) :
    automatedShare N I ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold automatedShare
  constructor <;> linarith

end AcemogluRestrepo2018
