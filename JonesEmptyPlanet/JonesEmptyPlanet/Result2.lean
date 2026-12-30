/-
SPDX-License-Identifier: Unlicense
-/
import JonesEmptyPlanet.Calculus
import JonesEmptyPlanet.Model
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Result 2: semi-endogenous growth with declining population

Jones (2022), Result 2, pp. 3495–3496, with the closed form derived in
Appendix A2, pp. 3517–3518. The ideas ODE is
`Ȧ / A = α N(t)^λ A(t)^{-β}`.
-/

namespace JonesEmptyPlanet.Result2

open Filter Real Set Topology
open JonesEmptyPlanet JonesEmptyPlanet.Calculus

/-- Initial ideas growth `g_{A0} = α N₀^λ A₀^{-β}`. -/
noncomputable def gA0 (α N₀ lam A₀ β : ℝ) : ℝ :=
  α * N₀ ^ lam * A₀ ^ (-β)

/-- Initial income growth `g_{y0} = σ g_{A0}`. -/
noncomputable def gy0 (σ α N₀ lam A₀ β : ℝ) : ℝ :=
  σ * gA0 α N₀ lam A₀ β

/-- Semi-endogenous elasticity ratio `γ = λ σ / β`. -/
noncomputable def gamma (lam σ β : ℝ) : ℝ :=
  lam * σ / β

/-- Auxiliary factor `1 + (β g_{A0} / (λ η)) (1 - exp(-λ η t))`. -/
noncomputable def phi (α N₀ lam A₀ β η t : ℝ) : ℝ :=
  1 + (β * gA0 α N₀ lam A₀ β / (lam * η)) * (1 - exp (-lam * η * t))

/-- Closed-form ideas path of Result 2 / Appendix A2. -/
noncomputable def knowledge (A₀ α N₀ lam β η t : ℝ) : ℝ :=
  A₀ * phi α N₀ lam A₀ β η t ^ (1 / β)

/-- Closed-form income per person. -/
noncomputable def incomePath (A₀ σ α N₀ lam β η t : ℝ) : ℝ :=
  knowledge A₀ α N₀ lam β η t ^ σ

/-- Empty Planet ideas limit, equation (7). -/
noncomputable def knowledgeStar (A₀ α N₀ lam β η : ℝ) : ℝ :=
  A₀ * (1 + β * gA0 α N₀ lam A₀ β / (lam * η)) ^ (1 / β)

/-- Empty Planet income limit, equation (7). -/
noncomputable def incomeStar (A₀ σ α N₀ lam β η : ℝ) : ℝ :=
  income0 A₀ σ *
    (1 + gy0 σ α N₀ lam A₀ β / (gamma lam σ β * η)) ^
      (gamma lam σ β / lam)

theorem gA0_pos {α N₀ lam A₀ β : ℝ}
    (hα : 0 < α) (hN : 0 < N₀) (hA : 0 < A₀) :
    0 < gA0 α N₀ lam A₀ β :=
  mul_pos (mul_pos hα (rpow_pos_of_pos hN lam)) (rpow_pos_of_pos hA _)

theorem gy0_pos {σ α N₀ lam A₀ β : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hN : 0 < N₀) (hA : 0 < A₀) :
    0 < gy0 σ α N₀ lam A₀ β :=
  mul_pos hσ (gA0_pos hα hN hA)

theorem gamma_pos {lam σ β : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) (hβ : 0 < β) :
    0 < gamma lam σ β :=
  div_pos (mul_pos hlam hσ) hβ

theorem phi_pos {α N₀ lam A₀ β η t : ℝ}
    (hα : 0 < α) (hN : 0 < N₀) (hlam : 0 < lam) (hA : 0 < A₀)
    (hβ : 0 < β) (hη : 0 < η) (ht : 0 ≤ t) :
    0 < phi α N₀ lam A₀ β η t := by
  have hcoef : 0 ≤ β * gA0 α N₀ lam A₀ β / (lam * η) :=
    div_nonneg (mul_nonneg hβ.le (gA0_pos hα hN hA).le)
      (mul_pos hlam hη).le
  have hexp : exp (-lam * η * t) ≤ 1 :=
    exp_le_one_iff.mpr (by nlinarith [mul_pos hlam hη])
  have hgap : 0 ≤ 1 - exp (-lam * η * t) := sub_nonneg.mpr hexp
  unfold phi
  nlinarith [mul_nonneg hcoef hgap]

theorem phi_zero (α N₀ lam A₀ β η : ℝ) :
    phi α N₀ lam A₀ β η 0 = 1 := by
  simp [phi]

theorem phi_gt_one {α N₀ lam A₀ β η t : ℝ}
    (hα : 0 < α) (hN : 0 < N₀) (hlam : 0 < lam) (hA : 0 < A₀)
    (hβ : 0 < β) (hη : 0 < η) (ht : 0 < t) :
    1 < phi α N₀ lam A₀ β η t := by
  have hcoef : 0 < β * gA0 α N₀ lam A₀ β / (lam * η) :=
    div_pos (mul_pos hβ (gA0_pos hα hN hA)) (mul_pos hlam hη)
  have hexp : exp (-lam * η * t) < 1 :=
    exp_lt_one_iff.mpr (by nlinarith [mul_pos hlam hη, ht])
  unfold phi
  nlinarith [mul_pos hcoef (sub_pos.mpr hexp)]

theorem hasDerivAt_phi {α N₀ lam A₀ β η t : ℝ}
    (hlam : lam ≠ 0) (hη : η ≠ 0) :
    HasDerivAt (phi α N₀ lam A₀ β η)
      (β * gA0 α N₀ lam A₀ β * exp (-lam * η * t)) t := by
  have hsub : HasDerivAt (fun u : ℝ => 1 - exp (-lam * η * u))
      (lam * η * exp (-lam * η * t)) t := by
    convert! (hasDerivAt_exp_neg_mul (lam * η) t).const_sub 1 using 1
    · simp [neg_mul]
    · simp [neg_mul]
  have hmul := hsub.const_mul (β * gA0 α N₀ lam A₀ β / (lam * η))
  convert! hmul.const_add 1 using 1
  field_simp [hlam, hη]

theorem knowledge_pos {A₀ α N₀ lam β η t : ℝ}
    (hA : 0 < A₀) (hphi : 0 < phi α N₀ lam A₀ β η t) :
    0 < knowledge A₀ α N₀ lam β η t :=
  mul_pos hA (rpow_pos_of_pos hphi _)

theorem knowledge_zero {A₀ α N₀ lam β η : ℝ} :
    knowledge A₀ α N₀ lam β η 0 = A₀ := by
  simp [knowledge, phi_zero, one_rpow]

theorem hasDerivAt_knowledge {A₀ α N₀ lam β η t : ℝ}
    (hA : 0 < A₀) (hβ : 0 < β) (hlam : lam ≠ 0) (hη : η ≠ 0)
    (hphi : 0 < phi α N₀ lam A₀ β η t) :
    HasDerivAt (knowledge A₀ α N₀ lam β η)
      (knowledge A₀ α N₀ lam β η t *
        (gA0 α N₀ lam A₀ β * exp (-lam * η * t) /
          phi α N₀ lam A₀ β η t)) t := by
  have hpow := (hasDerivAt_phi (α := α) (N₀ := N₀) (A₀ := A₀) (β := β)
    (t := t) hlam hη).rpow_const (p := 1 / β) (Or.inl (ne_of_gt hphi))
  have hmul := hpow.const_mul A₀
  refine hmul.congr_deriv ?_
  unfold knowledge
  have hpow' : phi α N₀ lam A₀ β η t ^ (1 / β - 1) =
      phi α N₀ lam A₀ β η t ^ (1 / β) /
        phi α N₀ lam A₀ β η t :=
    rpow_sub_one (ne_of_gt hphi) (1 / β)
  rw [hpow']
  field_simp [ne_of_gt hphi, ne_of_gt hβ]

theorem knowledge_growthRate {A₀ α N₀ lam β η t : ℝ}
    (hA : 0 < A₀) (hβ : 0 < β) (hlam : lam ≠ 0) (hη : η ≠ 0)
    (hphi : 0 < phi α N₀ lam A₀ β η t) :
    deriv (knowledge A₀ α N₀ lam β η) t /
        knowledge A₀ α N₀ lam β η t =
      gA0 α N₀ lam A₀ β * exp (-lam * η * t) /
        phi α N₀ lam A₀ β η t := by
  have hpos := knowledge_pos hA hphi
  rw [(hasDerivAt_knowledge hA hβ hlam hη hphi).deriv]
  exact mul_div_cancel_left₀ _ (ne_of_gt hpos)

theorem population_rpow {N₀ lam η t : ℝ} (hN : 0 < N₀) :
    population N₀ η t ^ lam = N₀ ^ lam * exp (-lam * η * t) := by
  unfold population
  rw [mul_rpow hN.le (exp_pos _).le]
  have hexp : exp (-η * t) ^ lam = exp (-lam * η * t) := by
    rw [rpow_def_of_pos (exp_pos _), log_exp]
    congr 1
    ring
  rw [hexp]

theorem knowledge_rpow_beta {A₀ α N₀ lam β η t : ℝ}
    (hA : 0 < A₀) (hβ : β ≠ 0) (hphi : 0 < phi α N₀ lam A₀ β η t) :
    knowledge A₀ α N₀ lam β η t ^ β = A₀ ^ β * phi α N₀ lam A₀ β η t := by
  unfold knowledge
  rw [mul_rpow hA.le (rpow_pos_of_pos hphi _).le]
  have : (phi α N₀ lam A₀ β η t ^ (1 / β)) ^ β =
      phi α N₀ lam A₀ β η t := by
    simpa [one_div] using rpow_inv_rpow hphi.le hβ
  rw [this]

theorem knowledge_ode {A₀ α N₀ lam β η t : ℝ}
    (hα : 0 < α) (hN : 0 < N₀) (hlam : 0 < lam) (hA : 0 < A₀)
    (hβ : 0 < β) (hη : 0 < η) (ht : 0 ≤ t) :
    deriv (knowledge A₀ α N₀ lam β η) t /
        knowledge A₀ α N₀ lam β η t =
      α * population N₀ η t ^ lam *
        knowledge A₀ α N₀ lam β η t ^ (-β) := by
  have hphi := phi_pos hα hN hlam hA hβ hη ht
  have hApos := knowledge_pos hA hphi
  rw [knowledge_growthRate hA hβ (ne_of_gt hlam) (ne_of_gt hη) hphi]
  have hpow := knowledge_rpow_beta (A₀ := A₀) (α := α) (N₀ := N₀)
    (lam := lam) (β := β) (η := η) (t := t) hA (ne_of_gt hβ) hphi
  have hneg : knowledge A₀ α N₀ lam β η t ^ (-β) =
      (knowledge A₀ α N₀ lam β η t ^ β)⁻¹ :=
    rpow_neg hApos.le β
  rw [hneg, hpow, population_rpow hN]
  unfold gA0
  have hAβ : A₀ ^ β ≠ 0 := ne_of_gt (rpow_pos_of_pos hA β)
  have hφ : phi α N₀ lam A₀ β η t ≠ 0 := ne_of_gt hphi
  field_simp [hAβ, hφ]
  rw [rpow_neg hA.le]
  field_simp [hAβ]

/-- The closed form satisfies the Result 2 ODE and initial condition. -/
theorem knowledge_solves {A₀ α N₀ lam β η : ℝ}
    (hα : 0 < α) (hN : 0 < N₀) (hlam : 0 < lam) (hA : 0 < A₀)
    (hβ : 0 < β) (hη : 0 < η) :
    knowledge A₀ α N₀ lam β η 0 = A₀ ∧
      (∀ t, 0 ≤ t → 0 < knowledge A₀ α N₀ lam β η t) ∧
      (∀ t, 0 ≤ t → DifferentiableAt ℝ (knowledge A₀ α N₀ lam β η) t) ∧
      ∀ t, 0 ≤ t →
        deriv (knowledge A₀ α N₀ lam β η) t /
            knowledge A₀ α N₀ lam β η t =
          α * population N₀ η t ^ lam *
            knowledge A₀ α N₀ lam β η t ^ (-β) :=
  ⟨knowledge_zero,
    fun t ht => knowledge_pos hA (phi_pos (t := t) hα hN hlam hA hβ hη ht),
    fun t ht =>
      (hasDerivAt_knowledge (t := t) hA hβ (ne_of_gt hlam) (ne_of_gt hη)
        (phi_pos hα hN hlam hA hβ hη ht)).differentiableAt,
    fun t ht => knowledge_ode (t := t) hα hN hlam hA hβ hη ht⟩

/-- Integrating factor used for uniqueness in Appendix A2. -/
noncomputable def powerIntegrating
    (A : ℝ → ℝ) (α N₀ lam β η t : ℝ) : ℝ :=
  A t ^ β + (β * α * N₀ ^ lam / (lam * η)) * exp (-(lam * η) * t)

theorem hasDerivAt_powerIntegrating {A : ℝ → ℝ} {α N₀ lam β η t : ℝ}
    (hN : 0 < N₀) (hlam : lam ≠ 0) (hη : η ≠ 0)
    (hA : 0 < A t) (hdiff : DifferentiableAt ℝ A t)
    (hODE : deriv A t / A t =
      α * population N₀ η t ^ lam * A t ^ (-β)) :
    HasDerivAt (powerIntegrating A α N₀ lam β η) 0 t := by
  have hpow := hdiff.hasDerivAt.rpow_const (p := β) (Or.inl (ne_of_gt hA))
  have hexp := (hasDerivAt_exp_neg_mul (lam * η) t).const_mul
    (β * α * N₀ ^ lam / (lam * η))
  have hsum := hpow.add hexp
  refine hsum.congr_deriv ?_
  have hA' : deriv A t = α * population N₀ η t ^ lam * A t ^ (1 - β) := by
    have hdiv : deriv A t = (deriv A t / A t) * A t := by
      field_simp [ne_of_gt hA]
    rw [hdiv, hODE]
    have hpowA : A t ^ (-β) * A t = A t ^ (1 - β) := by
      rw [← rpow_add_one (ne_of_gt hA)]
      ring_nf
    calc
      α * population N₀ η t ^ lam * A t ^ (-β) * A t
          = α * population N₀ η t ^ lam * (A t ^ (-β) * A t) := by ring
      _ = α * population N₀ η t ^ lam * A t ^ (1 - β) := by rw [hpowA]
  have hmul : deriv A t * β * A t ^ (β - 1) =
      β * α * population N₀ η t ^ lam := by
    rw [hA']
    have hcancel : A t ^ (1 - β) * A t ^ (β - 1) = 1 := by
      rw [← rpow_add hA]
      ring_nf
      exact rpow_zero _
    calc
      α * population N₀ η t ^ lam * A t ^ (1 - β) * β * A t ^ (β - 1)
          = β * α * population N₀ η t ^ lam *
              (A t ^ (1 - β) * A t ^ (β - 1)) := by ring
      _ = β * α * population N₀ η t ^ lam := by rw [hcancel, mul_one]
  have hpop := population_rpow (N₀ := N₀) (lam := lam) (η := η) (t := t) hN
  rw [hmul, hpop]
  field_simp [hlam, hη]
  ring

/-- Every positive differentiable solution of the Result 2 ODE equals the
closed form of Appendix A2. -/
theorem knowledge_unique {A : ℝ → ℝ} {A₀ α N₀ lam β η : ℝ}
    (hα : 0 < α) (hN : 0 < N₀) (hlam : 0 < lam) (hA0 : 0 < A₀)
    (hβ : 0 < β) (hη : 0 < η)
    (hApos : ∀ t, 0 ≤ t → 0 < A t) (hinit : A 0 = A₀)
    (hdiff : ∀ t, 0 ≤ t → DifferentiableAt ℝ A t)
    (hODE : ∀ t, 0 ≤ t →
      deriv A t / A t = α * population N₀ η t ^ lam * A t ^ (-β))
    {t : ℝ} (ht : 0 ≤ t) :
    A t = knowledge A₀ α N₀ lam β η t := by
  have hFdiff : ∀ u, 0 ≤ u →
      DifferentiableAt ℝ (powerIntegrating A α N₀ lam β η) u := by
    intro u hu
    exact (hasDerivAt_powerIntegrating hN (ne_of_gt hlam) (ne_of_gt hη)
      (hApos u hu) (hdiff u hu) (hODE u hu)).differentiableAt
  have hFderiv : ∀ u, 0 ≤ u →
      deriv (powerIntegrating A α N₀ lam β η) u = 0 := by
    intro u hu
    exact (hasDerivAt_powerIntegrating hN (ne_of_gt hlam) (ne_of_gt hη)
      (hApos u hu) (hdiff u hu) (hODE u hu)).deriv
  have hconst := eq_of_deriv_eq_zero_Ici hFdiff hFderiv ht
  have hpow :
      A t ^ β + (β * α * N₀ ^ lam / (lam * η)) * exp (-(lam * η) * t) =
        A₀ ^ β + β * α * N₀ ^ lam / (lam * η) := by
    simpa [powerIntegrating, hinit] using hconst
  have hpow' :
      A t ^ β + (β * α * N₀ ^ lam / (lam * η)) * exp (-lam * η * t) =
        A₀ ^ β + β * α * N₀ ^ lam / (lam * η) := by
    simpa [neg_mul] using hpow
  have hcoef : β * α * N₀ ^ lam =
      A₀ ^ β * (β * gA0 α N₀ lam A₀ β) := by
    unfold gA0
    have hAβ : A₀ ^ (-β) * A₀ ^ β = 1 := by
      rw [← rpow_add hA0]
      simp
    calc
      β * α * N₀ ^ lam
          = β * α * N₀ ^ lam * (A₀ ^ (-β) * A₀ ^ β) := by rw [hAβ, mul_one]
      _ = A₀ ^ β * (β * (α * N₀ ^ lam * A₀ ^ (-β))) := by ring
  have hphi :
      A t ^ β = A₀ ^ β * phi α N₀ lam A₀ β η t := by
    have hden : lam * η ≠ 0 := mul_ne_zero (ne_of_gt hlam) (ne_of_gt hη)
    have hc :
        β * α * N₀ ^ lam / (lam * η) =
          A₀ ^ β * (β * gA0 α N₀ lam A₀ β / (lam * η)) := by
      rw [hcoef]
      field_simp [hden]
    calc
      A t ^ β
          = A₀ ^ β + β * α * N₀ ^ lam / (lam * η) *
              (1 - exp (-lam * η * t)) := by
            linarith [hpow']
      _ = A₀ ^ β + A₀ ^ β * (β * gA0 α N₀ lam A₀ β / (lam * η)) *
              (1 - exp (-lam * η * t)) := by
            rw [hc]
      _ = A₀ ^ β * phi α N₀ lam A₀ β η t := by
            unfold phi
            ring
  have hAeq : A t = (A t ^ β) ^ (1 / β) := by
    simpa [one_div] using (rpow_rpow_inv (hApos t ht).le (ne_of_gt hβ)).symm
  have hphiPos := phi_pos hα hN hlam hA0 hβ hη ht
  rw [hAeq, hphi, mul_rpow (rpow_nonneg hA0.le β) hphiPos.le]
  have hroot : (A₀ ^ β) ^ (1 / β) = A₀ := by
    simpa [one_div] using rpow_rpow_inv hA0.le (ne_of_gt hβ)
  rw [hroot]
  rfl

theorem phi_tendsto_limit {α N₀ lam A₀ β η : ℝ} (hlam : 0 < lam) (hη : 0 < η) :
    Tendsto (phi α N₀ lam A₀ β η) atTop
      (𝓝 (1 + β * gA0 α N₀ lam A₀ β / (lam * η))) := by
  have hexp0 : Tendsto (fun t : ℝ => exp (-(lam * η) * t)) atTop (𝓝 0) :=
    tendsto_exp_neg_mul_atTop (mul_pos hlam hη)
  have hexp : Tendsto (fun t : ℝ => exp (-lam * η * t)) atTop (𝓝 0) :=
    hexp0.congr fun t => by simp [neg_mul]
  have hinner :
      Tendsto (fun t : ℝ => 1 - exp (-lam * η * t)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  have hmul := hinner.const_mul (β * gA0 α N₀ lam A₀ β / (lam * η))
  have hphi := hmul.const_add 1
  have hphi' : Tendsto
      (fun t => 1 + β * gA0 α N₀ lam A₀ β / (lam * η) *
        (1 - exp (-lam * η * t))) atTop
      (𝓝 (1 + β * gA0 α N₀ lam A₀ β / (lam * η))) := by
    simpa using hphi
  refine hphi'.congr ?_
  intro t
  simp [phi]

theorem knowledge_tendsto_star {A₀ α N₀ lam β η : ℝ}
    (hα : 0 < α) (hN : 0 < N₀) (hlam : 0 < lam) (hA : 0 < A₀)
    (hβ : 0 < β) (hη : 0 < η) :
    Tendsto (knowledge A₀ α N₀ lam β η) atTop
      (𝓝 (knowledgeStar A₀ α N₀ lam β η)) := by
  have hphi := phi_tendsto_limit (α := α) (N₀ := N₀) (A₀ := A₀) (β := β)
    hlam hη
  have hlimPos : 0 < 1 + β * gA0 α N₀ lam A₀ β / (lam * η) := by
    have : 0 ≤ β * gA0 α N₀ lam A₀ β / (lam * η) :=
      div_nonneg (mul_nonneg hβ.le (gA0_pos hα hN hA).le)
        (mul_pos hlam hη).le
    linarith
  have hpow := hphi.rpow_const (p := 1 / β) (Or.inl (ne_of_gt hlimPos))
  have hmul := hpow.const_mul A₀
  change Tendsto (knowledge A₀ α N₀ lam β η) atTop
    (𝓝 (A₀ * (1 + β * gA0 α N₀ lam A₀ β / (lam * η)) ^ (1 / β)))
  exact hmul

theorem phi_income_form {σ α N₀ lam A₀ β η t : ℝ}
    (hlam : lam ≠ 0) (hβ : β ≠ 0) (hη : η ≠ 0) (hσ : σ ≠ 0) :
    phi α N₀ lam A₀ β η t =
      1 + gy0 σ α N₀ lam A₀ β / (gamma lam σ β * η) *
        (1 - exp (-lam * η * t)) := by
  have hβ0 : β ≠ 0 := hβ
  unfold phi gy0 gamma gA0
  field_simp [hlam, hβ0, hη, hσ]

theorem incomePath_eq {A₀ σ α N₀ lam β η t : ℝ}
    (hA : 0 < A₀) (hphi : 0 < phi α N₀ lam A₀ β η t) (hβ : β ≠ 0) :
    incomePath A₀ σ α N₀ lam β η t =
      income0 A₀ σ * phi α N₀ lam A₀ β η t ^ (σ / β) := by
  unfold incomePath knowledge income0
  rw [mul_rpow hA.le (rpow_nonneg hphi.le _)]
  have : (phi α N₀ lam A₀ β η t ^ (1 / β)) ^ σ =
      phi α N₀ lam A₀ β η t ^ (σ / β) := by
    rw [← rpow_mul hphi.le]
    congr 1
    field_simp [hβ]
  rw [this]

theorem incomePath_eq_gamma {A₀ σ α N₀ lam β η t : ℝ}
    (hA : 0 < A₀) (hphi : 0 < phi α N₀ lam A₀ β η t)
    (hlam : lam ≠ 0) (hβ : β ≠ 0) :
    incomePath A₀ σ α N₀ lam β η t =
      income0 A₀ σ * phi α N₀ lam A₀ β η t ^ (gamma lam σ β / lam) := by
  rw [incomePath_eq hA hphi hβ]
  congr 2
  unfold gamma
  field_simp [hlam, hβ]

theorem income_tendsto_star {A₀ σ α N₀ lam β η : ℝ}
    (hα : 0 < α) (hN : 0 < N₀) (hlam : 0 < lam) (hA : 0 < A₀)
    (hβ : 0 < β) (hη : 0 < η) (hσ : 0 < σ) :
    Tendsto (incomePath A₀ σ α N₀ lam β η) atTop
      (𝓝 (incomeStar A₀ σ α N₀ lam β η)) := by
  have hAstar := knowledge_tendsto_star hα hN hlam hA hβ hη
  have hne : knowledgeStar A₀ α N₀ lam β η ≠ 0 := by
    have hlimPos : 0 < 1 + β * gA0 α N₀ lam A₀ β / (lam * η) := by
      have : 0 ≤ β * gA0 α N₀ lam A₀ β / (lam * η) :=
        div_nonneg (mul_nonneg hβ.le (gA0_pos hα hN hA).le)
          (mul_pos hlam hη).le
      linarith
    exact ne_of_gt (mul_pos hA (rpow_pos_of_pos hlimPos _))
  have hpow := hAstar.rpow_const (p := σ) (Or.inl hne)
  have hstar :
      knowledgeStar A₀ α N₀ lam β η ^ σ =
        incomeStar A₀ σ α N₀ lam β η := by
    unfold knowledgeStar incomeStar income0
    have hlimPos : 0 ≤ 1 + β * gA0 α N₀ lam A₀ β / (lam * η) := by
      have : 0 ≤ β * gA0 α N₀ lam A₀ β / (lam * η) :=
        div_nonneg (mul_nonneg hβ.le (gA0_pos hα hN hA).le)
          (mul_pos hlam hη).le
      linarith
    rw [mul_rpow hA.le (rpow_nonneg hlimPos _)]
    have hbase :
        1 + β * gA0 α N₀ lam A₀ β / (lam * η) =
          1 + gy0 σ α N₀ lam A₀ β / (gamma lam σ β * η) := by
      unfold gy0 gamma gA0
      field_simp [ne_of_gt hlam, ne_of_gt hβ, ne_of_gt hη, ne_of_gt hσ]
    have hexp :
        ((1 + β * gA0 α N₀ lam A₀ β / (lam * η)) ^ (1 / β)) ^ σ =
          (1 + gy0 σ α N₀ lam A₀ β / (gamma lam σ β * η)) ^
            (gamma lam σ β / lam) := by
      rw [← rpow_mul hlimPos, hbase]
      congr 1
      unfold gamma
      field_simp [ne_of_gt hlam, ne_of_gt hβ]
    rw [hexp]
  change Tendsto (fun t => knowledge A₀ α N₀ lam β η t ^ σ) atTop
    (𝓝 (incomeStar A₀ σ α N₀ lam β η))
  simpa [hstar] using hpow

theorem knowledge_strictMonoOn {A₀ α N₀ lam β η : ℝ}
    (hα : 0 < α) (hN : 0 < N₀) (hlam : 0 < lam) (hA : 0 < A₀)
    (hβ : 0 < β) (hη : 0 < η) :
    StrictMonoOn (knowledge A₀ α N₀ lam β η) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) ?_ ?_
  · intro t ht
    exact (hasDerivAt_knowledge (t := t) hA hβ (ne_of_gt hlam) (ne_of_gt hη)
      (phi_pos hα hN hlam hA hβ hη ht)).continuousAt.continuousWithinAt
  · intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    have hphi := phi_pos hα hN hlam hA hβ hη ht0
    have hder := (hasDerivAt_knowledge (t := t) hA hβ (ne_of_gt hlam)
      (ne_of_gt hη) hphi).deriv
    rw [hder]
    have hApos := knowledge_pos hA hphi
    refine mul_pos hApos ?_
    exact div_pos (mul_pos (gA0_pos hα hN hA) (exp_pos _)) hphi

/-- **Result 2.** Uniqueness and Empty Planet limits for any positive
differentiable solution of the semi-endogenous ODE with `η > 0`. Existence of
the closed form is proved in `knowledge_solves`. Jones (2022), pp. 3495–3496,
equation (7), and Appendix A2. -/
theorem result2 {A : ℝ → ℝ} {A₀ σ α N₀ lam β η : ℝ}
    (hA0 : 0 < A₀) (hσ : 0 < σ) (hα : 0 < α) (hN : 0 < N₀)
    (hlam : 0 < lam) (hβ : 0 < β) (hη : 0 < η)
    (hApos : ∀ t, 0 ≤ t → 0 < A t) (hinit : A 0 = A₀)
    (hdiff : ∀ t, 0 ≤ t → DifferentiableAt ℝ A t)
    (hODE : ∀ t, 0 ≤ t →
      deriv A t / A t = α * population N₀ η t ^ lam * A t ^ (-β)) :
    (∀ t, 0 ≤ t → A t = knowledge A₀ α N₀ lam β η t) ∧
      StrictMonoOn (knowledge A₀ α N₀ lam β η) (Ici 0) ∧
      Tendsto (knowledge A₀ α N₀ lam β η) atTop
        (𝓝 (knowledgeStar A₀ α N₀ lam β η)) ∧
      Tendsto (incomePath A₀ σ α N₀ lam β η) atTop
        (𝓝 (incomeStar A₀ σ α N₀ lam β η)) :=
  ⟨fun t ht =>
      knowledge_unique (t := t) hα hN hlam hA0 hβ hη hApos hinit hdiff hODE ht,
    knowledge_strictMonoOn hα hN hlam hA0 hβ hη,
    knowledge_tendsto_star hα hN hlam hA0 hβ hη,
    income_tendsto_star hα hN hlam hA0 hβ hη hσ⟩

end JonesEmptyPlanet.Result2
