/-
SPDX-License-Identifier: Unlicense
-/
import AcemogluRestrepo2018.Model
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
