/-
SPDX-License-Identifier: Unlicense
-/
import JonesEmptyPlanet.Calculus
import JonesEmptyPlanet.Result2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transition growth rate for Result 2

Jones (2022), p. 3496. Along the semi-endogenous Empty Planet path, income
growth is positive, strictly decreasing, strictly below the frozen-technology
rate after date zero, and tends to zero.
-/

namespace JonesEmptyPlanet.Transition

open Filter Real Set Topology
open JonesEmptyPlanet JonesEmptyPlanet.Calculus JonesEmptyPlanet.Result2

/-- Income growth rate along the Result 2 closed form. -/
noncomputable def incomeGrowth (A₀ σ α N₀ lam β η t : ℝ) : ℝ :=
  deriv (incomePath A₀ σ α N₀ lam β η) t /
    incomePath A₀ σ α N₀ lam β η t

theorem hasDerivAt_incomePath {A₀ σ α N₀ lam β η t : ℝ}
    (hα : 0 < α) (hN : 0 < N₀) (hlam : 0 < lam) (hA : 0 < A₀)
    (hβ : 0 < β) (hη : 0 < η) (ht : 0 ≤ t) :
    HasDerivAt (incomePath A₀ σ α N₀ lam β η)
      (incomePath A₀ σ α N₀ lam β η t *
        (gy0 σ α N₀ lam A₀ β * exp (-lam * η * t) /
          phi α N₀ lam A₀ β η t)) t := by
  have hphi := phi_pos hα hN hlam hA hβ hη ht
  have hApos := knowledge_pos hA hphi
  have hpow := (hasDerivAt_knowledge (t := t) hA hβ (ne_of_gt hlam)
    (ne_of_gt hη) hphi).rpow_const (p := σ) (Or.inl (ne_of_gt hApos))
  refine hpow.congr_deriv ?_
  unfold incomePath
  have hsub : knowledge A₀ α N₀ lam β η t ^ (σ - 1) =
      knowledge A₀ α N₀ lam β η t ^ σ /
        knowledge A₀ α N₀ lam β η t :=
    rpow_sub_one (ne_of_gt hApos) σ
  rw [hsub]
  field_simp [ne_of_gt hApos]
  simp [gy0]
  ring

theorem incomePath_pos {A₀ σ α N₀ lam β η t : ℝ}
    (hα : 0 < α) (hN : 0 < N₀) (hlam : 0 < lam) (hA : 0 < A₀)
    (hβ : 0 < β) (hη : 0 < η) (ht : 0 ≤ t) :
    0 < incomePath A₀ σ α N₀ lam β η t :=
  rpow_pos_of_pos (knowledge_pos hA (phi_pos hα hN hlam hA hβ hη ht)) σ

theorem incomeGrowth_eq_phi {A₀ σ α N₀ lam β η t : ℝ}
    (hα : 0 < α) (hN : 0 < N₀) (hlam : 0 < lam) (hA : 0 < A₀)
    (hβ : 0 < β) (hη : 0 < η) (ht : 0 ≤ t) :
    incomeGrowth A₀ σ α N₀ lam β η t =
      gy0 σ α N₀ lam A₀ β * exp (-lam * η * t) /
        phi α N₀ lam A₀ β η t := by
  have hpos := incomePath_pos (σ := σ) hα hN hlam hA hβ hη ht
  unfold incomeGrowth
  rw [(hasDerivAt_incomePath (σ := σ) hα hN hlam hA hβ hη ht).deriv]
  exact mul_div_cancel_left₀ _ (ne_of_gt hpos)

theorem incomeGrowth_eq_ratio {A₀ σ α N₀ lam β η t : ℝ}
    (hα : 0 < α) (hN : 0 < N₀) (hlam : 0 < lam) (hA : 0 < A₀)
    (hβ : 0 < β) (hη : 0 < η) (hσ : 0 < σ) (ht : 0 ≤ t) :
    incomeGrowth A₀ σ α N₀ lam β η t =
      gy0 σ α N₀ lam A₀ β *
        (incomePath A₀ σ α N₀ lam β η t / income0 A₀ σ) ^
          (-lam / gamma lam σ β) *
        exp (-lam * η * t) := by
  have hphi := phi_pos hα hN hlam hA hβ hη ht
  have hy0 : 0 < income0 A₀ σ := income0_pos hA
  rw [incomeGrowth_eq_phi hα hN hlam hA hβ hη ht]
  have hy := incomePath_eq_gamma (σ := σ) hA hphi (ne_of_gt hlam) (ne_of_gt hβ)
  have hratio :
      incomePath A₀ σ α N₀ lam β η t / income0 A₀ σ =
        phi α N₀ lam A₀ β η t ^ (gamma lam σ β / lam) := by
    rw [hy]
    field_simp [ne_of_gt hy0]
  have hγ : gamma lam σ β ≠ 0 := ne_of_gt (gamma_pos hlam hσ hβ)
  have hpow :
      (phi α N₀ lam A₀ β η t ^ (gamma lam σ β / lam)) ^
          (-lam / gamma lam σ β) =
        (phi α N₀ lam A₀ β η t)⁻¹ := by
    rw [← rpow_mul hphi.le]
    have hexp : gamma lam σ β / lam * (-lam / gamma lam σ β) = -1 := by
      field_simp [ne_of_gt hlam, hγ]
    rw [hexp, rpow_neg_one]
  rw [hratio, hpow]
  field_simp [ne_of_gt hphi]

theorem incomeGrowth_eq_closed {A₀ σ α N₀ lam β η t : ℝ}
    (hα : 0 < α) (hN : 0 < N₀) (hlam : 0 < lam) (hA : 0 < A₀)
    (hβ : 0 < β) (hη : 0 < η) (hσ : 0 < σ) (ht : 0 ≤ t) :
    incomeGrowth A₀ σ α N₀ lam β η t =
      gy0 σ α N₀ lam A₀ β * exp (-lam * η * t) /
        (1 + gy0 σ α N₀ lam A₀ β / (gamma lam σ β * η) *
          (1 - exp (-lam * η * t))) := by
  rw [incomeGrowth_eq_phi hα hN hlam hA hβ hη ht]
  rw [phi_income_form (t := t) (ne_of_gt hlam) (ne_of_gt hβ)
    (ne_of_gt hη) (ne_of_gt hσ)]

theorem incomeGrowth_pos {A₀ σ α N₀ lam β η t : ℝ}
    (hα : 0 < α) (hN : 0 < N₀) (hlam : 0 < lam) (hA : 0 < A₀)
    (hβ : 0 < β) (hη : 0 < η) (hσ : 0 < σ) (ht : 0 ≤ t) :
    0 < incomeGrowth A₀ σ α N₀ lam β η t := by
  rw [incomeGrowth_eq_phi hα hN hlam hA hβ hη ht]
  exact div_pos (mul_pos (gy0_pos hσ hα hN hA) (exp_pos _))
    (phi_pos hα hN hlam hA hβ hη ht)

theorem phi_strictMonoOn {α N₀ lam A₀ β η : ℝ}
    (hα : 0 < α) (hN : 0 < N₀) (hlam : 0 < lam) (hA : 0 < A₀)
    (hβ : 0 < β) (hη : 0 < η) :
    StrictMonoOn (phi α N₀ lam A₀ β η) (Ici 0) := by
  intro s hs t ht hst
  have hcoef : 0 < β * gA0 α N₀ lam A₀ β / (lam * η) :=
    div_pos (mul_pos hβ (gA0_pos hα hN hA)) (mul_pos hlam hη)
  have hexp : exp (-lam * η * t) < exp (-lam * η * s) := by
    refine exp_lt_exp.mpr ?_
    have : 0 < lam * η := mul_pos hlam hη
    nlinarith
  unfold phi
  nlinarith [mul_lt_mul_of_pos_left (sub_lt_sub_left hexp 1) hcoef]

theorem incomeGrowth_strictAntiOn {A₀ σ α N₀ lam β η : ℝ}
    (hα : 0 < α) (hN : 0 < N₀) (hlam : 0 < lam) (hA : 0 < A₀)
    (hβ : 0 < β) (hη : 0 < η) (hσ : 0 < σ) :
    StrictAntiOn (incomeGrowth A₀ σ α N₀ lam β η) (Ici 0) := by
  intro s hs t ht hst
  have hs0 : 0 ≤ s := hs
  have ht0 : 0 ≤ t := ht
  rw [incomeGrowth_eq_phi hα hN hlam hA hβ hη hs0,
    incomeGrowth_eq_phi hα hN hlam hA hβ hη ht0]
  have hφs := phi_pos hα hN hlam hA hβ hη hs0
  have hφt := phi_pos hα hN hlam hA hβ hη ht0
  have hφmono := phi_strictMonoOn hα hN hlam hA hβ hη hs ht hst
  have hexp : exp (-lam * η * t) < exp (-lam * η * s) := by
    refine exp_lt_exp.mpr ?_
    nlinarith [mul_pos hlam hη]
  have hgy := gy0_pos (lam := lam) (β := β) hσ hα hN hA
  have hnum : gy0 σ α N₀ lam A₀ β * exp (-lam * η * t) <
      gy0 σ α N₀ lam A₀ β * exp (-lam * η * s) :=
    mul_lt_mul_of_pos_left hexp hgy
  have hleft :
      gy0 σ α N₀ lam A₀ β * exp (-lam * η * t) * phi α N₀ lam A₀ β η s <
        gy0 σ α N₀ lam A₀ β * exp (-lam * η * s) *
          phi α N₀ lam A₀ β η t := by
    have h1 := mul_lt_mul_of_pos_right hnum hφs
    have h2 := mul_lt_mul_of_pos_left hφmono
      (mul_pos hgy (exp_pos (x := -lam * η * s)))
    exact h1.trans h2
  exact (div_lt_div_iff₀ hφt hφs).mpr hleft

theorem incomeGrowth_lt_frozen {A₀ σ α N₀ lam β η t : ℝ}
    (hα : 0 < α) (hN : 0 < N₀) (hlam : 0 < lam) (hA : 0 < A₀)
    (hβ : 0 < β) (hη : 0 < η) (hσ : 0 < σ) (ht : 0 < t) :
    incomeGrowth A₀ σ α N₀ lam β η t <
      gy0 σ α N₀ lam A₀ β * exp (-lam * η * t) := by
  have ht0 : 0 ≤ t := ht.le
  rw [incomeGrowth_eq_phi hα hN hlam hA hβ hη ht0]
  have hφ := phi_gt_one hα hN hlam hA hβ hη ht
  have hnum : 0 < gy0 σ α N₀ lam A₀ β * exp (-lam * η * t) :=
    mul_pos (gy0_pos hσ hα hN hA) (exp_pos _)
  exact (div_lt_iff₀ (phi_pos hα hN hlam hA hβ hη ht0)).mpr
    (by nlinarith)

theorem incomeGrowth_tendsto_zero {A₀ σ α N₀ lam β η : ℝ}
    (hα : 0 < α) (hN : 0 < N₀) (hlam : 0 < lam) (hA : 0 < A₀)
    (hβ : 0 < β) (hη : 0 < η) :
    Tendsto (incomeGrowth A₀ σ α N₀ lam β η) atTop (𝓝 0) := by
  have hnum : Tendsto
      (fun t : ℝ => gy0 σ α N₀ lam A₀ β * exp (-lam * η * t))
      atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun t : ℝ => exp (-(lam * η) * t)) atTop (𝓝 0) :=
      tendsto_exp_neg_mul_atTop (mul_pos hlam hη)
    have hexp : Tendsto (fun t : ℝ => exp (-lam * η * t)) atTop (𝓝 0) :=
      hexp0.congr fun t => by simp [neg_mul]
    simpa using hexp.const_mul (gy0 σ α N₀ lam A₀ β)
  have hden := phi_tendsto_limit (α := α) (N₀ := N₀) (A₀ := A₀) (β := β)
    hlam hη
  have hlimPos : 0 < 1 + β * gA0 α N₀ lam A₀ β / (lam * η) := by
    have : 0 ≤ β * gA0 α N₀ lam A₀ β / (lam * η) :=
      div_nonneg (mul_nonneg hβ.le (gA0_pos hα hN hA).le)
        (mul_pos hlam hη).le
    linarith
  have hquot := hnum.div hden (ne_of_gt hlimPos)
  have hzero :
      (0 : ℝ) / (1 + β * gA0 α N₀ lam A₀ β / (lam * η)) = 0 :=
    zero_div _
  have hquot0 : Tendsto
      ((fun t => gy0 σ α N₀ lam A₀ β * exp (-lam * η * t)) /
        phi α N₀ lam A₀ β η) atTop (𝓝 0) := by
    simpa [hzero] using hquot
  refine hquot0.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (incomeGrowth_eq_phi hα hN hlam hA hβ hη ht).symm

/-- Transition growth-rate claims of Jones (2022), p. 3496. -/
theorem transition_growth {A₀ σ α N₀ lam β η : ℝ}
    (hA0 : 0 < A₀) (hσ : 0 < σ) (hα : 0 < α) (hN : 0 < N₀)
    (hlam : 0 < lam) (hβ : 0 < β) (hη : 0 < η) :
    (∀ t, 0 ≤ t →
      incomeGrowth A₀ σ α N₀ lam β η t =
        gy0 σ α N₀ lam A₀ β *
          (incomePath A₀ σ α N₀ lam β η t / income0 A₀ σ) ^
            (-lam / gamma lam σ β) *
          exp (-lam * η * t)) ∧
      (∀ t, 0 ≤ t →
        incomeGrowth A₀ σ α N₀ lam β η t =
          gy0 σ α N₀ lam A₀ β * exp (-lam * η * t) /
            (1 + gy0 σ α N₀ lam A₀ β / (gamma lam σ β * η) *
              (1 - exp (-lam * η * t)))) ∧
      (∀ t, 0 ≤ t → 0 < incomeGrowth A₀ σ α N₀ lam β η t) ∧
      StrictAntiOn (incomeGrowth A₀ σ α N₀ lam β η) (Ici 0) ∧
      (∀ t, 0 < t →
        incomeGrowth A₀ σ α N₀ lam β η t <
          gy0 σ α N₀ lam A₀ β * exp (-lam * η * t)) ∧
      Tendsto (incomeGrowth A₀ σ α N₀ lam β η) atTop (𝓝 0) :=
  ⟨fun t ht => incomeGrowth_eq_ratio (t := t) hα hN hlam hA0 hβ hη hσ ht,
    fun t ht => incomeGrowth_eq_closed (t := t) hα hN hlam hA0 hβ hη hσ ht,
    fun t ht => incomeGrowth_pos (t := t) hα hN hlam hA0 hβ hη hσ ht,
    incomeGrowth_strictAntiOn hα hN hlam hA0 hβ hη hσ,
    fun t ht => incomeGrowth_lt_frozen (t := t) hα hN hlam hA0 hβ hη hσ ht,
    incomeGrowth_tendsto_zero hα hN hlam hA0 hβ hη⟩

end JonesEmptyPlanet.Transition
