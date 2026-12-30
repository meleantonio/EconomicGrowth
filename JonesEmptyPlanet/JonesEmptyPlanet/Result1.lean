/-
SPDX-License-Identifier: Unlicense
-/
import JonesEmptyPlanet.Calculus
import JonesEmptyPlanet.Model
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Result 1: endogenous growth with declining population

Jones (2022), Result 1, p. 3494, with the closed form derived in Appendix A1,
p. 3516. The ideas ODE is `Ȧ / A = α N(t)` with `N(t) = N₀ exp(-η t)`.
-/

namespace JonesEmptyPlanet.Result1

open Filter Real Set Topology
open JonesEmptyPlanet JonesEmptyPlanet.Calculus

/-- Initial ideas growth `g_{A0} = α N₀`. -/
noncomputable def gA0 (α N₀ : ℝ) : ℝ := α * N₀

/-- Initial income growth `g_{y0} = σ g_{A0}`. -/
noncomputable def gy0 (σ α N₀ : ℝ) : ℝ := σ * gA0 α N₀

/-- Closed-form ideas path of Result 1 / Appendix A1. -/
noncomputable def knowledge (A₀ α N₀ η t : ℝ) : ℝ :=
  A₀ * exp ((gA0 α N₀ / η) * (1 - exp (-η * t)))

/-- Closed-form income per person `y(t) = A(t)^σ`. -/
noncomputable def incomePath (A₀ σ α N₀ η t : ℝ) : ℝ :=
  knowledge A₀ α N₀ η t ^ σ

/-- Empty Planet ideas limit `A* = A₀ exp(g_{A0} / η)`. -/
noncomputable def knowledgeStar (A₀ α N₀ η : ℝ) : ℝ :=
  A₀ * exp (gA0 α N₀ / η)

/-- Empty Planet income limit `y* = y₀ exp(g_{y0} / η)`. -/
noncomputable def incomeStar (A₀ σ α N₀ η : ℝ) : ℝ :=
  income0 A₀ σ * exp (gy0 σ α N₀ / η)

theorem gA0_pos {α N₀ : ℝ} (hα : 0 < α) (hN : 0 < N₀) : 0 < gA0 α N₀ :=
  mul_pos hα hN

theorem gy0_pos {σ α N₀ : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hN : 0 < N₀) :
    0 < gy0 σ α N₀ :=
  mul_pos hσ (gA0_pos hα hN)

theorem knowledge_pos {A₀ α N₀ η t : ℝ} (hA : 0 < A₀) :
    0 < knowledge A₀ α N₀ η t :=
  mul_pos hA (exp_pos _)

theorem knowledge_zero (A₀ α N₀ η : ℝ) :
    knowledge A₀ α N₀ η 0 = A₀ := by
  simp [knowledge]

theorem hasDerivAt_knowledge {A₀ α N₀ η t : ℝ} (hη : η ≠ 0) :
    HasDerivAt (knowledge A₀ α N₀ η)
      (knowledge A₀ α N₀ η t * (gA0 α N₀ * exp (-η * t))) t := by
  have hsub : HasDerivAt (fun u : ℝ => 1 - exp (-η * u))
      (η * exp (-η * t)) t := by
    convert! (hasDerivAt_exp_neg_mul η t).const_sub 1 using 1
    ring
  have hinner :
      HasDerivAt (fun u : ℝ => (gA0 α N₀ / η) * (1 - exp (-η * u)))
        (gA0 α N₀ * exp (-η * t)) t := by
    convert! hsub.const_mul (gA0 α N₀ / η) using 1
    field_simp [hη]
  have hexpA := hinner.exp.const_mul A₀
  convert! hexpA using 1
  unfold knowledge
  ring

theorem knowledge_growthRate {A₀ α N₀ η t : ℝ} (hA : 0 < A₀) (hη : η ≠ 0) :
    deriv (knowledge A₀ α N₀ η) t / knowledge A₀ α N₀ η t =
      gA0 α N₀ * exp (-η * t) := by
  have hpos := knowledge_pos (A₀ := A₀) (α := α) (N₀ := N₀) (η := η) (t := t) hA
  rw [(hasDerivAt_knowledge (A₀ := A₀) (α := α) (N₀ := N₀) hη).deriv]
  exact mul_div_cancel_left₀ _ (ne_of_gt hpos)

theorem knowledge_ode {A₀ α N₀ η t : ℝ} (hA : 0 < A₀) (hη : η ≠ 0) :
    deriv (knowledge A₀ α N₀ η) t / knowledge A₀ α N₀ η t =
      α * population N₀ η t := by
  rw [knowledge_growthRate hA hη]
  simp [gA0, population]
  ring

/-- The closed form satisfies the Result 1 ODE and initial condition. -/
theorem knowledge_solves {A₀ α N₀ η : ℝ} (hA : 0 < A₀) (hη : 0 < η) :
    knowledge A₀ α N₀ η 0 = A₀ ∧
      (∀ t, 0 ≤ t → 0 < knowledge A₀ α N₀ η t) ∧
      (∀ t, 0 ≤ t → DifferentiableAt ℝ (knowledge A₀ α N₀ η) t) ∧
      ∀ t, 0 ≤ t →
        deriv (knowledge A₀ α N₀ η) t / knowledge A₀ α N₀ η t =
          α * population N₀ η t :=
  ⟨knowledge_zero A₀ α N₀ η, fun _ _ => knowledge_pos hA,
    fun t _ => (hasDerivAt_knowledge (t := t) (ne_of_gt hη)).differentiableAt,
    fun t _ => knowledge_ode (t := t) hA (ne_of_gt hη)⟩

/-- Integrating factor used for uniqueness in Appendix A1. -/
noncomputable def logIntegrating (A : ℝ → ℝ) (α N₀ η t : ℝ) : ℝ :=
  log (A t) + (gA0 α N₀ / η) * exp (-η * t)

theorem hasDerivAt_logIntegrating {A : ℝ → ℝ} {α N₀ η t : ℝ}
    (hη : η ≠ 0) (hA : 0 < A t) (hdiff : DifferentiableAt ℝ A t)
    (hODE : deriv A t / A t = α * population N₀ η t) :
    HasDerivAt (logIntegrating A α N₀ η) 0 t := by
  have hlog : HasDerivAt (fun u => log (A u)) (deriv A t / A t) t :=
    hdiff.hasDerivAt.log (ne_of_gt hA)
  have hexp := (hasDerivAt_exp_neg_mul η t).const_mul (gA0 α N₀ / η)
  have hsum := hlog.add hexp
  convert! hsum using 1
  have hODE' : deriv A t / A t = gA0 α N₀ * exp (-η * t) := by
    simpa [gA0, population, mul_assoc] using hODE
  rw [hODE']
  field_simp [hη]
  ring

/-- Every positive differentiable solution of the Result 1 ODE equals the
closed form of Appendix A1. -/
theorem knowledge_unique {A : ℝ → ℝ} {A₀ α N₀ η : ℝ}
    (hA0 : 0 < A₀) (hη : 0 < η)
    (hApos : ∀ t, 0 ≤ t → 0 < A t) (hinit : A 0 = A₀)
    (hdiff : ∀ t, 0 ≤ t → DifferentiableAt ℝ A t)
    (hODE : ∀ t, 0 ≤ t → deriv A t / A t = α * population N₀ η t)
    {t : ℝ} (ht : 0 ≤ t) :
    A t = knowledge A₀ α N₀ η t := by
  have hη0 : η ≠ 0 := ne_of_gt hη
  have hFdiff : ∀ u, 0 ≤ u → DifferentiableAt ℝ (logIntegrating A α N₀ η) u := by
    intro u hu
    exact (hasDerivAt_logIntegrating hη0 (hApos u hu) (hdiff u hu)
      (hODE u hu)).differentiableAt
  have hFderiv : ∀ u, 0 ≤ u → deriv (logIntegrating A α N₀ η) u = 0 := by
    intro u hu
    exact (hasDerivAt_logIntegrating hη0 (hApos u hu) (hdiff u hu)
      (hODE u hu)).deriv
  have hconst := eq_of_deriv_eq_zero_Ici hFdiff hFderiv ht
  have hlog :
      log (A t) + (gA0 α N₀ / η) * exp (-η * t) =
        log A₀ + gA0 α N₀ / η := by
    simpa [logIntegrating, hinit] using hconst
  have hlogA :
      log (A t) = log A₀ + (gA0 α N₀ / η) * (1 - exp (-η * t)) := by
    linarith
  have hAeq : A t = exp (log (A t)) := (exp_log (hApos t ht)).symm
  rw [hAeq, hlogA, exp_add, exp_log hA0]
  simp [knowledge]

theorem knowledge_strictMonoOn {A₀ α N₀ η : ℝ}
    (hA : 0 < A₀) (hα : 0 < α) (hN : 0 < N₀) (hη : 0 < η) :
    StrictMonoOn (knowledge A₀ α N₀ η) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) ?_ ?_
  · intro t _
    exact (hasDerivAt_knowledge (t := t) (ne_of_gt hη)).continuousAt.continuousWithinAt
  · intro t _
    have hder := (hasDerivAt_knowledge (A₀ := A₀) (α := α) (N₀ := N₀)
      (η := η) (t := t) (ne_of_gt hη)).deriv
    rw [hder]
    exact mul_pos (knowledge_pos hA) (mul_pos (gA0_pos hα hN) (exp_pos _))

theorem knowledge_growth_pos {A₀ α N₀ η t : ℝ}
    (hA : 0 < A₀) (hα : 0 < α) (hN : 0 < N₀) (hη : 0 < η) :
    0 < deriv (knowledge A₀ α N₀ η) t / knowledge A₀ α N₀ η t := by
  rw [knowledge_growthRate hA (ne_of_gt hη)]
  exact mul_pos (gA0_pos hα hN) (exp_pos _)

theorem knowledge_growth_tendsto_zero {A₀ α N₀ η : ℝ}
    (hA : 0 < A₀) (hη : 0 < η) :
    Tendsto (fun t =>
        deriv (knowledge A₀ α N₀ η) t / knowledge A₀ α N₀ η t)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ => gA0 α N₀ * exp (-η * t)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_atTop hη).const_mul (gA0 α N₀)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
  exact (knowledge_growthRate (t := t) hA (ne_of_gt hη)).symm

theorem knowledge_tendsto_star {A₀ α N₀ η : ℝ} (hη : 0 < η) :
    Tendsto (knowledge A₀ α N₀ η) atTop (𝓝 (knowledgeStar A₀ α N₀ η)) := by
  have hexp : Tendsto (fun t : ℝ => exp (-η * t)) atTop (𝓝 0) :=
    tendsto_exp_neg_mul_atTop hη
  have hinner :
      Tendsto (fun t : ℝ => (gA0 α N₀ / η) * (1 - exp (-η * t)))
        atTop (𝓝 (gA0 α N₀ / η)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul
      (gA0 α N₀ / η)
    simpa using h
  have hmul : Tendsto
      (fun t : ℝ => A₀ * exp ((gA0 α N₀ / η) * (1 - exp (-η * t))))
      atTop (𝓝 (A₀ * exp (gA0 α N₀ / η))) :=
    ((continuous_exp.tendsto _).comp hinner).const_mul A₀
  change Tendsto (knowledge A₀ α N₀ η) atTop
    (𝓝 (A₀ * exp (gA0 α N₀ / η)))
  exact hmul

theorem incomePath_eq {A₀ σ α N₀ η t : ℝ} (hA : 0 < A₀) :
    incomePath A₀ σ α N₀ η t =
      income0 A₀ σ *
        exp ((gy0 σ α N₀ / η) * (1 - exp (-η * t))) := by
  unfold incomePath knowledge income0
  rw [mul_rpow hA.le (exp_pos _).le]
  have hexp : exp ((gA0 α N₀ / η) * (1 - exp (-η * t))) ^ σ =
      exp (σ * ((gA0 α N₀ / η) * (1 - exp (-η * t)))) := by
    rw [rpow_def_of_pos (exp_pos _), log_exp, mul_comm]
  rw [hexp]
  congr 1
  simp [gy0, gA0]
  ring

theorem incomePath_zero (A₀ σ α N₀ η : ℝ) :
    incomePath A₀ σ α N₀ η 0 = income0 A₀ σ := by
  simp [incomePath, knowledge_zero, income0]

theorem hasDerivAt_incomePath {A₀ σ α N₀ η t : ℝ}
    (hA : 0 < A₀) (hη : η ≠ 0) :
    HasDerivAt (incomePath A₀ σ α N₀ η)
      (incomePath A₀ σ α N₀ η t * (gy0 σ α N₀ * exp (-η * t))) t := by
  have hApos := knowledge_pos (A₀ := A₀) (α := α) (N₀ := N₀) (η := η) (t := t) hA
  have hpow := (hasDerivAt_knowledge (A₀ := A₀) (α := α) (N₀ := N₀)
    (η := η) (t := t) hη).rpow_const (p := σ) (Or.inl (ne_of_gt hApos))
  refine hpow.congr_deriv ?_
  unfold incomePath
  have hpow' : knowledge A₀ α N₀ η t ^ (σ - 1) =
      knowledge A₀ α N₀ η t ^ σ / knowledge A₀ α N₀ η t :=
    rpow_sub_one (ne_of_gt hApos) σ
  rw [hpow']
  field_simp [ne_of_gt hApos]
  simp [gy0]
  ring

theorem income_growthRate {A₀ σ α N₀ η t : ℝ}
    (hA : 0 < A₀) (hη : η ≠ 0) :
    deriv (incomePath A₀ σ α N₀ η) t / incomePath A₀ σ α N₀ η t =
      gy0 σ α N₀ * exp (-η * t) := by
  have hpos : 0 < incomePath A₀ σ α N₀ η t :=
    rpow_pos_of_pos (knowledge_pos hA) σ
  rw [(hasDerivAt_incomePath hA hη).deriv]
  exact mul_div_cancel_left₀ _ (ne_of_gt hpos)

theorem income_strictMonoOn {A₀ σ α N₀ η : ℝ}
    (hA : 0 < A₀) (hσ : 0 < σ) (hα : 0 < α) (hN : 0 < N₀) (hη : 0 < η) :
    StrictMonoOn (incomePath A₀ σ α N₀ η) (Ici 0) :=
  strictMonoOn_rpow hσ (fun _ _ => knowledge_pos hA)
    (knowledge_strictMonoOn hA hα hN hη)

theorem income_growth_pos {A₀ σ α N₀ η t : ℝ}
    (hA : 0 < A₀) (hσ : 0 < σ) (hα : 0 < α) (hN : 0 < N₀) (hη : 0 < η) :
    0 < deriv (incomePath A₀ σ α N₀ η) t /
      incomePath A₀ σ α N₀ η t := by
  rw [income_growthRate hA (ne_of_gt hη)]
  exact mul_pos (gy0_pos hσ hα hN) (exp_pos _)

theorem income_growth_tendsto_zero {A₀ σ α N₀ η : ℝ}
    (hA : 0 < A₀) (hη : 0 < η) :
    Tendsto (fun t =>
        deriv (incomePath A₀ σ α N₀ η) t /
          incomePath A₀ σ α N₀ η t) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ => gy0 σ α N₀ * exp (-η * t)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_atTop hη).const_mul (gy0 σ α N₀)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
  exact (income_growthRate (t := t) hA (ne_of_gt hη)).symm

theorem income_tendsto_star {A₀ σ α N₀ η : ℝ} (hA : 0 < A₀) (hη : 0 < η) :
    Tendsto (incomePath A₀ σ α N₀ η) atTop
      (𝓝 (incomeStar A₀ σ α N₀ η)) := by
  have hAstar := knowledge_tendsto_star (A₀ := A₀) (α := α) (N₀ := N₀) hη
  have hne : knowledgeStar A₀ α N₀ η ≠ 0 :=
    ne_of_gt (mul_pos hA (exp_pos _))
  have hpow := hAstar.rpow_const (p := σ) (Or.inl hne)
  have hstar :
      knowledgeStar A₀ α N₀ η ^ σ = incomeStar A₀ σ α N₀ η := by
    unfold knowledgeStar incomeStar income0
    rw [mul_rpow hA.le (exp_pos _).le]
    have hexp : exp (gA0 α N₀ / η) ^ σ = exp (σ * (gA0 α N₀ / η)) := by
      rw [rpow_def_of_pos (exp_pos _), log_exp, mul_comm]
    rw [hexp]
    congr 1
    simp [gy0, gA0]
    ring
  change Tendsto (fun t => knowledge A₀ α N₀ η t ^ σ) atTop
    (𝓝 (incomeStar A₀ σ α N₀ η))
  simpa [hstar] using hpow

/-- **Result 1.** Existence, uniqueness, monotonicity, and Empty Planet limits
for endogenous growth with `η > 0`. Jones (2022), p. 3494 and Appendix A1. -/
theorem result1 {A : ℝ → ℝ} {A₀ σ α N₀ η : ℝ}
    (hA0 : 0 < A₀) (hσ : 0 < σ) (hα : 0 < α) (hN : 0 < N₀) (hη : 0 < η)
    (hApos : ∀ t, 0 ≤ t → 0 < A t) (hinit : A 0 = A₀)
    (hdiff : ∀ t, 0 ≤ t → DifferentiableAt ℝ A t)
    (hODE : ∀ t, 0 ≤ t → deriv A t / A t = α * population N₀ η t) :
    (∀ t, 0 ≤ t → A t = knowledge A₀ α N₀ η t) ∧
      StrictMonoOn (knowledge A₀ α N₀ η) (Ici 0) ∧
      StrictMonoOn (incomePath A₀ σ α N₀ η) (Ici 0) ∧
      (∀ t, 0 ≤ t →
        0 < deriv (knowledge A₀ α N₀ η) t /
          knowledge A₀ α N₀ η t) ∧
      (∀ t, 0 ≤ t →
        0 < deriv (incomePath A₀ σ α N₀ η) t /
          incomePath A₀ σ α N₀ η t) ∧
      Tendsto (fun t =>
          deriv (knowledge A₀ α N₀ η) t /
            knowledge A₀ α N₀ η t) atTop (𝓝 0) ∧
      Tendsto (fun t =>
          deriv (incomePath A₀ σ α N₀ η) t /
            incomePath A₀ σ α N₀ η t) atTop (𝓝 0) ∧
      Tendsto (knowledge A₀ α N₀ η) atTop
        (𝓝 (knowledgeStar A₀ α N₀ η)) ∧
      Tendsto (incomePath A₀ σ α N₀ η) atTop
        (𝓝 (incomeStar A₀ σ α N₀ η)) :=
  ⟨fun t ht => knowledge_unique (t := t) hA0 hη hApos hinit hdiff hODE ht,
    knowledge_strictMonoOn hA0 hα hN hη,
    income_strictMonoOn hA0 hσ hα hN hη,
    fun _ _ => knowledge_growth_pos hA0 hα hN hη,
    fun _ _ => income_growth_pos hA0 hσ hα hN hη,
    knowledge_growth_tendsto_zero hA0 hη,
    income_growth_tendsto_zero hA0 hη,
    knowledge_tendsto_star hη,
    income_tendsto_star hA0 hη⟩

end JonesEmptyPlanet.Result1
