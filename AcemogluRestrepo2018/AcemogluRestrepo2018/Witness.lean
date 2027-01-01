/-
SPDX-License-Identifier: Unlicense
-/
import AcemogluRestrepo2018.Wages
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
