import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.NormNum
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
-/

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

/-
SPDX-License-Identifier: Unlicense
-/

/-!
# Competitive factor prices as partial derivatives of `Y`

Acemoglu and Restrepo (2018), AER 108(6), 1488–1542, DOI 10.1257/aer.20160696.
Internal proposition and page locations were **not verified** against the AER
full text. Symmetric-productivity CES baseline only: constant `A_K, A_L > 0`,
not the general schedule `γ_L(i)/γ_K(i)`.

The closed forms
`R = Y^{1/σ} θ^{1/σ} A_K^p K^{-1/σ}` and
`W = Y^{1/σ} (1-θ)^{1/σ} A_L^p L^{-1/σ}`
are proved equal to `∂Y/∂K` and `∂Y/∂L`.
-/

namespace AcemogluRestrepo2018

open Real

theorem hasDerivAt_u_K {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hAK : 0 < AK) :
    HasDerivAt (fun K' => u K' L AK AL σ θ)
      (θ ^ (1 / σ) * (AK * p σ * (AK * K) ^ (p σ - 1))) K := by
  have hAKK : AK * K ≠ 0 := (mul_pos hAK hK).ne'
  have hpow : HasDerivAt (fun K' => (AK * K') ^ p σ)
      (AK * p σ * (AK * K) ^ (p σ - 1)) K := by
    have h := ((hasDerivAt_id K).const_mul AK).rpow_const (p := p σ)
      (Or.inl hAKK)
    simpa [mul_one, mul_assoc, mul_left_comm, mul_comm] using h
  have hterm := hpow.const_mul (θ ^ (1 / σ))
  have hconst : HasDerivAt
      (fun _ : ℝ => (1 - θ) ^ (1 / σ) * (AL * L) ^ p σ) 0 K :=
    hasDerivAt_const K _
  convert! hterm.add hconst using 1
  ring

theorem hasDerivAt_u_L {K L AK AL σ θ : ℝ}
    (hL : 0 < L) (hAL : 0 < AL) :
    HasDerivAt (fun L' => u K L' AK AL σ θ)
      ((1 - θ) ^ (1 / σ) * (AL * p σ * (AL * L) ^ (p σ - 1))) L := by
  have hALL : AL * L ≠ 0 := (mul_pos hAL hL).ne'
  have hpow : HasDerivAt (fun L' => (AL * L') ^ p σ)
      (AL * p σ * (AL * L) ^ (p σ - 1)) L := by
    have h := ((hasDerivAt_id L).const_mul AL).rpow_const (p := p σ)
      (Or.inl hALL)
    simpa [mul_one, mul_assoc, mul_left_comm, mul_comm] using h
  have hterm := hpow.const_mul ((1 - θ) ^ (1 / σ))
  have hconst : HasDerivAt
      (fun _ : ℝ => θ ^ (1 / σ) * (AK * K) ^ p σ) 0 L :=
    hasDerivAt_const L _
  convert! hconst.add hterm using 1
  ring

theorem mul_rpow_sub_one {A K r : ℝ} (hA : 0 < A) (hK : 0 < K) :
    A * (A * K) ^ (r - 1) = A ^ r * K ^ (r - 1) := by
  rw [mul_rpow hA.le hK.le, rpow_sub_one hA.ne']
  field_simp [hA.ne']

theorem hasDerivAt_Y_K {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    HasDerivAt (fun K' => Y K' L AK AL σ θ) (R K L AK AL σ θ) K := by
  have hu := u_pos hK hL hAK hAL hσ hθ0 hθ1
  have hp0 := p_ne_zero hσ hσ1
  have hout :=
    (hasDerivAt_u_K (L := L) (AL := AL) (σ := σ) (θ := θ) hK hAK).rpow_const
      (p := 1 / p σ) (Or.inl hu.ne')
  convert! hout using 1
  have hpow := mul_rpow_sub_one (r := p σ) hAK hK
  have hKexp : K ^ (p σ - 1) = K ^ (-1 / σ) := by rw [p_sub_one hσ]
  have hYpow :
      u K L AK AL σ θ ^ (1 / p σ - 1) =
        Y K L AK AL σ θ ^ (1 / σ) := by
    have h1p : 1 / p σ - 1 = 1 / (σ - 1) := by
      rw [one_div_p hσ hσ1]
      field_simp [sub_ne_zero.mpr hσ1]
      ring
    rw [h1p]
    exact (Y_rpow_inv_sigma hK hL hAK hAL hσ hσ1 hθ0 hθ1).symm
  refine Eq.symm ?_
  rw [hYpow]
  unfold R Y
  field_simp [hp0]
  rw [hpow, hKexp, neg_div]

theorem hasDerivAt_Y_L {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    HasDerivAt (fun L' => Y K L' AK AL σ θ) (W K L AK AL σ θ) L := by
  have hu := u_pos hK hL hAK hAL hσ hθ0 hθ1
  have hp0 := p_ne_zero hσ hσ1
  have hout :=
    (hasDerivAt_u_L (K := K) (AK := AK) (σ := σ) (θ := θ) hL hAL).rpow_const
      (p := 1 / p σ) (Or.inl hu.ne')
  convert! hout using 1
  have hpow := mul_rpow_sub_one (r := p σ) hAL hL
  have hLexp : L ^ (p σ - 1) = L ^ (-1 / σ) := by rw [p_sub_one hσ]
  have hYpow :
      u K L AK AL σ θ ^ (1 / p σ - 1) =
        Y K L AK AL σ θ ^ (1 / σ) := by
    have h1p : 1 / p σ - 1 = 1 / (σ - 1) := by
      rw [one_div_p hσ hσ1]
      field_simp [sub_ne_zero.mpr hσ1]
      ring
    rw [h1p]
    exact (Y_rpow_inv_sigma hK hL hAK hAL hσ hσ1 hθ0 hθ1).symm
  refine Eq.symm ?_
  rw [hYpow]
  unfold W Y
  field_simp [hp0]
  rw [mul_assoc, hpow, hLexp, neg_div, mul_assoc]

/-- The closed-form rental rate equals the partial derivative `∂Y/∂K`. -/
theorem rental_eq_deriv_Y {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    R K L AK AL σ θ = deriv (fun K' => Y K' L AK AL σ θ) K :=
  (hasDerivAt_Y_K hK hL hAK hAL hσ hσ1 hθ0 hθ1).deriv.symm

/-- The closed-form wage equals the partial derivative `∂Y/∂L`. -/
theorem wage_eq_deriv_Y {K L AK AL σ θ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hAK : 0 < AK) (hAL : 0 < AL)
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    W K L AK AL σ θ = deriv (fun L' => Y K L' AK AL σ θ) L :=
  (hasDerivAt_Y_L hK hL hAK hAL hσ hσ1 hθ0 hθ1).deriv.symm

end AcemogluRestrepo2018

/-
SPDX-License-Identifier: Unlicense
-/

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

/-
SPDX-License-Identifier: Unlicense
-/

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

/-
SPDX-License-Identifier: Unlicense
-/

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

/-
SPDX-License-Identifier: Unlicense
-/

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

/-
SPDX-License-Identifier: Unlicense
-/

/-!
# Exact rational witness at `σ = 1/2`

Acemoglu and Restrepo (2018), AER 108(6), 1488–1542, DOI 10.1257/aer.20160696.
Internal proposition and page locations were **not verified** against the AER
full text. Symmetric-productivity CES baseline only: constant `A_K, A_L > 0`,
not the general schedule `γ_L(i)/γ_K(i)`.

At `σ = 1/2`, `A_K K = 2`, `A_L L = 1` one has `θ* = 2/3`. At `θ = 1/2`:
`d log Y / dθ = 4/3 > 0`, `s_L = 2/3`, `d s_L / dθ = -16/9 < 0`, and
`d log W / dθ = -4/3 < 0`.
-/

namespace AcemogluRestrepo2018.Witness

open Real AcemogluRestrepo2018

/-- Capital stock of the witness economy. -/
def K : ℝ := 1

/-- Labour stock of the witness economy. -/
def L : ℝ := 1

/-- Capital task productivity of the witness economy. -/
def AK : ℝ := 2

/-- Labour task productivity of the witness economy. -/
def AL : ℝ := 1

/-- Elasticity of substitution of the witness economy. -/
noncomputable def σ : ℝ := 1 / 2

/-- Automated task share of the witness evaluation. -/
noncomputable def θ : ℝ := 1 / 2

theorem K_pos : 0 < K := by norm_num [K]
theorem L_pos : 0 < L := by norm_num [L]
theorem AK_pos : 0 < AK := by norm_num [AK]
theorem AL_pos : 0 < AL := by norm_num [AL]
theorem σ_pos : 0 < σ := by norm_num [σ]
theorem σ_ne_one : σ ≠ 1 := by norm_num [σ]
theorem θ_pos : 0 < θ := by norm_num [θ]
theorem θ_lt_one : θ < 1 := by norm_num [θ]

theorem p_eq : p σ = -1 := by
  unfold p σ
  norm_num

theorem thetaStar_eq : thetaStar K L AK AL = 2 / 3 := by
  unfold thetaStar K L AK AL
  norm_num

theorem yK_eq : yK AK K θ = 4 := by
  unfold yK AK K θ
  norm_num

theorem yL_eq : yL AL L θ = 2 := by
  unfold yL AL L θ
  norm_num

theorem u_eq : u K L AK AL σ θ = 3 / 8 := by
  have hp := p_eq
  unfold u
  rw [hp]
  have hθ : θ ^ (1 / σ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by
    unfold θ σ; norm_num
  have h1θ : (1 - θ) ^ (1 / σ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by
    unfold θ σ; norm_num
  have hAKK : (AK * K) ^ (-1 : ℝ) = 1 / 2 := by
    unfold AK K
    rw [rpow_neg_one]
    norm_num
  have hALL : (AL * L) ^ (-1 : ℝ) = 1 := by
    unfold AL L
    rw [rpow_neg_one]
    norm_num
  rw [hθ, h1θ, hAKK, hALL]
  have hhalf : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
    norm_num
  rw [hhalf]
  norm_num

theorem Y_eq : Y K L AK AL σ θ = 8 / 3 := by
  unfold Y
  rw [u_eq, p_eq]
  have : (1 / (-1 : ℝ)) = -1 := by norm_num
  rw [this, rpow_neg_one]
  norm_num

/-- Exact productivity derivative at the witness point. -/
theorem witness_log_Y_deriv :
    deriv (fun θ' => log (Y K L AK AL σ θ')) θ = 4 / 3 := by
  rw [productivity_effect_log_deriv K_pos L_pos AK_pos AL_pos σ_pos σ_ne_one
    θ_pos θ_lt_one, yK_eq, yL_eq, u_eq, p_eq]
  have h4 : (4 : ℝ) ^ (-1 : ℝ) = 1 / 4 := by
    rw [rpow_neg_one]; norm_num
  have h2 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
    rw [rpow_neg_one]; norm_num
  rw [h4, h2]
  unfold σ
  norm_num

theorem witness_log_Y_deriv_pos :
    0 < deriv (fun θ' => log (Y K L AK AL σ θ')) θ := by
  rw [witness_log_Y_deriv]
  norm_num

/-- Exact labour share at the witness point. -/
theorem witness_labour_share :
    labourShare K L AK AL σ θ = 2 / 3 := by
  rw [labour_share_eq K_pos L_pos AK_pos AL_pos σ_pos σ_ne_one θ_pos θ_lt_one]
  unfold taskOdds effectiveRatio θ K L AK AL σ
  have hodds : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  rw [hodds]
  have hratio : (2 * 1 / (1 * 1) : ℝ) = 2 := by norm_num
  have hp : p (1 / 2) = -1 := by
    unfold p; norm_num
  rw [hratio, hp]
  have h1 : (1 : ℝ) ^ (1 / (1 / 2) : ℝ) = 1 := one_rpow _
  have h2 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
    rw [rpow_neg_one]; norm_num
  rw [h1, h2]
  norm_num

/-- Exact labour-share derivative at the witness point. -/
theorem witness_labour_share_deriv :
    deriv (fun θ' => labourShare K L AK AL σ θ') θ = -16 / 9 := by
  have h := hasDerivAt_labourShare K_pos L_pos AK_pos AL_pos σ_pos σ_ne_one
    θ_pos θ_lt_one
  rw [h.deriv]
  unfold taskOdds effectiveRatio θ K L AK AL σ
  have hodds : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  have hp : p (1 / 2) = -1 := by
    unfold p; norm_num
  rw [hodds, hp]
  have hratio : (2 * 1 / (1 * 1) : ℝ) = 2 := by norm_num
  rw [hratio]
  have hpow1 : (1 : ℝ) ^ ((1 / (1 / 2) : ℝ) - 1) = 1 := by
    rw [show ((1 / (1 / 2) : ℝ) - 1) = 1 by norm_num, rpow_one]
  have hpow2 : (1 : ℝ) ^ (1 / (1 / 2) : ℝ) = 1 := one_rpow _
  have h2 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
    rw [rpow_neg_one]; norm_num
  have hden : (1 - 1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
  rw [hpow1, hpow2, h2, hden]
  norm_num

theorem witness_labour_share_deriv_neg :
    deriv (fun θ' => labourShare K L AK AL σ θ') θ < 0 := by
  rw [witness_labour_share_deriv]
  norm_num

/-- Exact wage log-derivative at the witness point. -/
theorem witness_log_W_deriv :
    deriv (fun θ' => log (W K L AK AL σ θ')) θ = -4 / 3 := by
  rw [wage_log_deriv_decomp K_pos L_pos AK_pos AL_pos σ_pos σ_ne_one
    θ_pos θ_lt_one, witness_log_Y_deriv]
  unfold σ θ
  norm_num

theorem witness_log_W_deriv_neg :
    deriv (fun θ' => log (W K L AK AL σ θ')) θ < 0 := by
  rw [witness_log_W_deriv]
  norm_num

/-- Combined exact rational witness. -/
theorem exact_rational_witness :
    thetaStar K L AK AL = 2 / 3 ∧
      deriv (fun θ' => log (Y K L AK AL σ θ')) θ = 4 / 3 ∧
      0 < deriv (fun θ' => log (Y K L AK AL σ θ')) θ ∧
      labourShare K L AK AL σ θ = 2 / 3 ∧
      deriv (fun θ' => labourShare K L AK AL σ θ') θ = -16 / 9 ∧
      deriv (fun θ' => labourShare K L AK AL σ θ') θ < 0 ∧
      deriv (fun θ' => log (W K L AK AL σ θ')) θ = -4 / 3 ∧
      deriv (fun θ' => log (W K L AK AL σ θ')) θ < 0 :=
  ⟨thetaStar_eq, witness_log_Y_deriv, witness_log_Y_deriv_pos,
    witness_labour_share, witness_labour_share_deriv,
    witness_labour_share_deriv_neg, witness_log_W_deriv,
    witness_log_W_deriv_neg⟩

end AcemogluRestrepo2018.Witness

set_option linter.style.longLine false

#print axioms AcemogluRestrepo2018.p
#print axioms AcemogluRestrepo2018.yK
#print axioms AcemogluRestrepo2018.yL
#print axioms AcemogluRestrepo2018.u
#print axioms AcemogluRestrepo2018.Y
#print axioms AcemogluRestrepo2018.R
#print axioms AcemogluRestrepo2018.W
#print axioms AcemogluRestrepo2018.labourShare
#print axioms AcemogluRestrepo2018.thetaStar
#print axioms AcemogluRestrepo2018.automatedShare
#print axioms AcemogluRestrepo2018.p_mul_sigma
#print axioms AcemogluRestrepo2018.p_ne_zero
#print axioms AcemogluRestrepo2018.one_div_p
#print axioms AcemogluRestrepo2018.one_sub_p
#print axioms AcemogluRestrepo2018.p_sub_one
#print axioms AcemogluRestrepo2018.one_div_sigma_sub_one
#print axioms AcemogluRestrepo2018.inv_sigma_pos
#print axioms AcemogluRestrepo2018.yK_pos
#print axioms AcemogluRestrepo2018.yL_pos
#print axioms AcemogluRestrepo2018.thetaStar_pos
#print axioms AcemogluRestrepo2018.thetaStar_lt_one
#print axioms AcemogluRestrepo2018.thetaStar_mem
#print axioms AcemogluRestrepo2018.yK_gt_yL_iff
#print axioms AcemogluRestrepo2018.yK_eq_yL_iff
#print axioms AcemogluRestrepo2018.u_term_K
#print axioms AcemogluRestrepo2018.u_term_L
#print axioms AcemogluRestrepo2018.u_eq_task_sum
#print axioms AcemogluRestrepo2018.u_pos
#print axioms AcemogluRestrepo2018.Y_pos
#print axioms AcemogluRestrepo2018.Y_rpow_p
#print axioms AcemogluRestrepo2018.Y_rpow_inv_sigma
#print axioms AcemogluRestrepo2018.R_pos
#print axioms AcemogluRestrepo2018.W_pos
#print axioms AcemogluRestrepo2018.labourShare_pos
#print axioms AcemogluRestrepo2018.automatedShare_mem
#print axioms AcemogluRestrepo2018.hasDerivAt_u_K
#print axioms AcemogluRestrepo2018.hasDerivAt_u_L
#print axioms AcemogluRestrepo2018.mul_rpow_sub_one
#print axioms AcemogluRestrepo2018.hasDerivAt_Y_K
#print axioms AcemogluRestrepo2018.hasDerivAt_Y_L
#print axioms AcemogluRestrepo2018.rental_eq_deriv_Y
#print axioms AcemogluRestrepo2018.wage_eq_deriv_Y
#print axioms AcemogluRestrepo2018.rental_div_AK
#print axioms AcemogluRestrepo2018.wage_div_AL
#print axioms AcemogluRestrepo2018.cost_ratio_lt_iff_unit_cost
#print axioms AcemogluRestrepo2018.unit_cost_lt_iff_yK_gt_yL
#print axioms AcemogluRestrepo2018.cost_minimising_adoption
#print axioms AcemogluRestrepo2018.yK_rpow_eq
#print axioms AcemogluRestrepo2018.yL_rpow_eq
#print axioms AcemogluRestrepo2018.hasDerivAt_u_theta
#print axioms AcemogluRestrepo2018.hasDerivAt_Y_theta
#print axioms AcemogluRestrepo2018.hasDerivAt_log_Y
#print axioms AcemogluRestrepo2018.productivity_effect_log_deriv
#print axioms AcemogluRestrepo2018.yK_rpow_gt_yL_iff
#print axioms AcemogluRestrepo2018.productivity_effect_pos_iff
#print axioms AcemogluRestrepo2018.productivity_effect_Y_pos_iff
#print axioms AcemogluRestrepo2018.taskOdds
#print axioms AcemogluRestrepo2018.effectiveRatio
#print axioms AcemogluRestrepo2018.labourShare_eq_kernel
#print axioms AcemogluRestrepo2018.labour_share_eq
#print axioms AcemogluRestrepo2018.taskOdds_pos
#print axioms AcemogluRestrepo2018.taskOdds_strictMonoOn
#print axioms AcemogluRestrepo2018.labourShare_inner_strictMono
#print axioms AcemogluRestrepo2018.labour_share_strictAntiOn
#print axioms AcemogluRestrepo2018.automation_lowers_labour_share
#print axioms AcemogluRestrepo2018.reinstatement_raises_labour_share
#print axioms AcemogluRestrepo2018.hasDerivAt_taskOdds
#print axioms AcemogluRestrepo2018.hasDerivAt_labourShare
#print axioms AcemogluRestrepo2018.labour_share_deriv_neg
#print axioms AcemogluRestrepo2018.hasDerivAt_W_theta
#print axioms AcemogluRestrepo2018.hasDerivAt_log_W
#print axioms AcemogluRestrepo2018.wage_log_deriv_decomp
#print axioms AcemogluRestrepo2018.wage_log_deriv_closed_eq
#print axioms AcemogluRestrepo2018.wage_log_deriv_closed
#print axioms AcemogluRestrepo2018.continuousAt_log_W_deriv_kernel
#print axioms AcemogluRestrepo2018.wage_log_deriv_at_thetaStar
#print axioms AcemogluRestrepo2018.wage_deriv_neg_of_log
#print axioms AcemogluRestrepo2018.exists_wage_reducing_automation
#print axioms AcemogluRestrepo2018.gross_substitutes_wage_reducing_automation
#print axioms AcemogluRestrepo2018.Witness.K
#print axioms AcemogluRestrepo2018.Witness.L
#print axioms AcemogluRestrepo2018.Witness.AK
#print axioms AcemogluRestrepo2018.Witness.AL
#print axioms AcemogluRestrepo2018.Witness.σ
#print axioms AcemogluRestrepo2018.Witness.θ
#print axioms AcemogluRestrepo2018.Witness.K_pos
#print axioms AcemogluRestrepo2018.Witness.L_pos
#print axioms AcemogluRestrepo2018.Witness.AK_pos
#print axioms AcemogluRestrepo2018.Witness.AL_pos
#print axioms AcemogluRestrepo2018.Witness.σ_pos
#print axioms AcemogluRestrepo2018.Witness.σ_ne_one
#print axioms AcemogluRestrepo2018.Witness.θ_pos
#print axioms AcemogluRestrepo2018.Witness.θ_lt_one
#print axioms AcemogluRestrepo2018.Witness.p_eq
#print axioms AcemogluRestrepo2018.Witness.thetaStar_eq
#print axioms AcemogluRestrepo2018.Witness.yK_eq
#print axioms AcemogluRestrepo2018.Witness.yL_eq
#print axioms AcemogluRestrepo2018.Witness.u_eq
#print axioms AcemogluRestrepo2018.Witness.Y_eq
#print axioms AcemogluRestrepo2018.Witness.witness_log_Y_deriv
#print axioms AcemogluRestrepo2018.Witness.witness_log_Y_deriv_pos
#print axioms AcemogluRestrepo2018.Witness.witness_labour_share
#print axioms AcemogluRestrepo2018.Witness.witness_labour_share_deriv
#print axioms AcemogluRestrepo2018.Witness.witness_labour_share_deriv_neg
#print axioms AcemogluRestrepo2018.Witness.witness_log_W_deriv
#print axioms AcemogluRestrepo2018.Witness.witness_log_W_deriv_neg
#print axioms AcemogluRestrepo2018.Witness.exact_rational_witness
