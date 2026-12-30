import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
set_option autoImplicit false

/-
SPDX-License-Identifier: Unlicense
-/

/-!
# Jones (2022) Empty Planet: primitives

Jones, C. I. (2022), *The End of Economic Growth? Unintended Consequences of a
Declining Population*, American Economic Review 112(11), 3489–3527,
DOI 10.1257/aer.20201605. Equations (1)–(3), pp. 3493–3494.

All parameters and initial values used below are strictly positive. Population
declines at the constant rate `η`. Output is `Y = A^σ N` and income per person
is `y = A^σ`.
-/

namespace JonesEmptyPlanet

open Real

/-- Population path `N(t) = N₀ exp(-η t)` of Jones (2022), used with (1)–(3). -/
noncomputable def population (N₀ η t : ℝ) : ℝ :=
  N₀ * exp (-η * t)

/-- Output `Y(t) = A(t)^σ N(t)`. -/
noncomputable def output (σ : ℝ) (A : ℝ → ℝ) (N₀ η t : ℝ) : ℝ :=
  A t ^ σ * population N₀ η t

/-- Income per person `y(t) = A(t)^σ`. -/
noncomputable def income (σ : ℝ) (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  A t ^ σ

/-- Initial income per person `y₀ = A₀^σ`. -/
noncomputable def income0 (A₀ σ : ℝ) : ℝ :=
  A₀ ^ σ

theorem population_pos {N₀ : ℝ} (hN : 0 < N₀) (η t : ℝ) :
    0 < population N₀ η t :=
  mul_pos hN (exp_pos _)

theorem population_zero (N₀ η : ℝ) : population N₀ η 0 = N₀ := by
  simp [population]

theorem income_eq_output_div {σ N₀ η t : ℝ} {A : ℝ → ℝ}
    (hN : 0 < N₀) :
    income σ A t = output σ A N₀ η t / population N₀ η t := by
  have hpop : population N₀ η t ≠ 0 := ne_of_gt (population_pos hN η t)
  unfold income output
  field_simp [hpop]

theorem income0_pos {A₀ σ : ℝ} (hA : 0 < A₀) : 0 < income0 A₀ σ :=
  rpow_pos_of_pos hA σ

theorem income_pos {σ t : ℝ} {A : ℝ → ℝ} (hA : 0 < A t) : 0 < income σ A t :=
  rpow_pos_of_pos hA σ

end JonesEmptyPlanet

/-
SPDX-License-Identifier: Unlicense
-/

/-!
# Analytic helpers for the Empty Planet paths

Uniqueness on `[0, ∞)` uses the mean value theorem: a function differentiable
at every nonnegative date with vanishing derivative is constant on that ray.
-/

namespace JonesEmptyPlanet.Calculus

open Filter Real Set Topology

/-- If `f` is differentiable at every `t ≥ 0` and `f' = 0` there, then `f` is
constant on `[0, ∞)`. -/
theorem eq_of_deriv_eq_zero_Ici {f : ℝ → ℝ}
    (hdiff : ∀ t, 0 ≤ t → DifferentiableAt ℝ f t)
    (hderiv : ∀ t, 0 ≤ t → deriv f t = 0) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 := by
  obtain ht0 | htpos := ht.eq_or_lt
  · simp [ht0]
  · have hcont : ContinuousOn f (Icc 0 t) := fun x hx =>
      (hdiff x hx.1).continuousAt.continuousWithinAt
    have hdiffOn : DifferentiableOn ℝ f (Ioo 0 t) := fun x hx =>
      (hdiff x hx.1.le).differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (f := f) htpos hcont hdiffOn
    have hc0 : 0 ≤ c := hc.1.le
    have htne : t ≠ 0 := ne_of_gt htpos
    have : (f t - f 0) / t = 0 := by
      simpa [hderiv c hc0, sub_zero] using hslope.symm
    have hmul : f t - f 0 = 0 := by
      have := (div_eq_zero_iff.mp this)
      exact this.resolve_right htne
    linarith

/-- The decaying exponential `exp(-c t)` tends to `0` as `t → ∞` when `c > 0`. -/
theorem tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => exp (-c * t)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun t : ℝ => c * t) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_id
  have hneg : Tendsto (fun t : ℝ => -c * t) atTop atBot := by
    refine (tendsto_neg_atTop_atBot.comp hmul).congr ?_
    intro t
    simp [neg_mul]
  exact tendsto_exp_atBot.comp hneg

/-- Derivative of `t ↦ exp(-c t)`. -/
theorem hasDerivAt_exp_neg_mul (c t : ℝ) :
    HasDerivAt (fun u : ℝ => exp (-c * u)) (-c * exp (-c * t)) t := by
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    ((hasDerivAt_id t).const_mul (-c)).exp

/-- Positive continuous strictly increasing powers preserve strict increase. -/
theorem strictMonoOn_rpow {f : ℝ → ℝ} {s : Set ℝ} {p : ℝ}
    (hp : 0 < p) (hf : ∀ t ∈ s, 0 < f t) (hmono : StrictMonoOn f s) :
    StrictMonoOn (fun t => f t ^ p) s := by
  intro x hx y hy hxy
  exact rpow_lt_rpow (hf x hx).le (hmono hx hy hxy) hp

end JonesEmptyPlanet.Calculus

/-
SPDX-License-Identifier: Unlicense
-/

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

/-
SPDX-License-Identifier: Unlicense
-/

/-!
# Contrast: constant population (`η = 0`)

Jones (2022), p. 3493. With constant population the endogenous-growth ODE
`Ȧ / A = α N₀` produces exponential ideas and income paths that diverge.
-/

namespace JonesEmptyPlanet.Contrast

open Filter Real Topology
open JonesEmptyPlanet JonesEmptyPlanet.Result1

/-- Constant-population ideas path `A(t) = A₀ exp(α N₀ t)`. -/
noncomputable def knowledge (A₀ α N₀ t : ℝ) : ℝ :=
  A₀ * exp (α * N₀ * t)

/-- Constant-population income path `y(t) = y₀ exp(σ α N₀ t)`. -/
noncomputable def incomePath (A₀ σ α N₀ t : ℝ) : ℝ :=
  knowledge A₀ α N₀ t ^ σ

theorem knowledge_pos {A₀ α N₀ t : ℝ} (hA : 0 < A₀) :
    0 < knowledge A₀ α N₀ t :=
  mul_pos hA (exp_pos _)

theorem knowledge_zero (A₀ α N₀ : ℝ) : knowledge A₀ α N₀ 0 = A₀ := by
  simp [knowledge]

theorem hasDerivAt_knowledge (A₀ α N₀ t : ℝ) :
    HasDerivAt (knowledge A₀ α N₀)
      (knowledge A₀ α N₀ t * (α * N₀)) t := by
  have hinner : HasDerivAt (fun u : ℝ => α * N₀ * u) (α * N₀) t := by
    simpa using (hasDerivAt_id t).const_mul (α * N₀)
  convert! hinner.exp.const_mul A₀ using 1
  unfold knowledge
  ring

theorem knowledge_ode {A₀ α N₀ t : ℝ} (hA : 0 < A₀) :
    deriv (knowledge A₀ α N₀) t / knowledge A₀ α N₀ t = α * N₀ := by
  have hpos := knowledge_pos (A₀ := A₀) (α := α) (N₀ := N₀) (t := t) hA
  rw [(hasDerivAt_knowledge A₀ α N₀ t).deriv]
  exact mul_div_cancel_left₀ _ (ne_of_gt hpos)

theorem population_const (N₀ t : ℝ) : population N₀ 0 t = N₀ := by
  simp [population]

/-- The constant-population closed form solves the `η = 0` ODE. -/
theorem knowledge_solves {A₀ α N₀ : ℝ} (hA : 0 < A₀) :
    knowledge A₀ α N₀ 0 = A₀ ∧
      (∀ t, 0 < knowledge A₀ α N₀ t) ∧
      (∀ t, DifferentiableAt ℝ (knowledge A₀ α N₀) t) ∧
      ∀ t, deriv (knowledge A₀ α N₀) t / knowledge A₀ α N₀ t =
        α * population N₀ 0 t :=
  ⟨knowledge_zero A₀ α N₀, fun _ => knowledge_pos hA,
    fun t => (hasDerivAt_knowledge A₀ α N₀ t).differentiableAt,
    fun t => by
      rw [knowledge_ode hA, population_const]⟩

theorem incomePath_eq {A₀ σ α N₀ t : ℝ} (hA : 0 < A₀) :
    incomePath A₀ σ α N₀ t =
      income0 A₀ σ * exp (σ * α * N₀ * t) := by
  unfold incomePath knowledge income0
  rw [mul_rpow hA.le (exp_pos _).le]
  have hexp : exp (α * N₀ * t) ^ σ = exp (σ * (α * N₀ * t)) := by
    rw [rpow_def_of_pos (exp_pos _), log_exp, mul_comm]
  rw [hexp]
  ring_nf

theorem incomePath_zero {A₀ σ α N₀ : ℝ} :
    incomePath A₀ σ α N₀ 0 = income0 A₀ σ := by
  simp [incomePath, knowledge_zero, income0]

theorem knowledge_tendsto_atTop {A₀ α N₀ : ℝ}
    (hA : 0 < A₀) (hα : 0 < α) (hN : 0 < N₀) :
    Tendsto (knowledge A₀ α N₀) atTop atTop := by
  have hrate : 0 < α * N₀ := mul_pos hα hN
  have hlin : Tendsto (fun t : ℝ => α * N₀ * t) atTop atTop :=
    Tendsto.const_mul_atTop hrate tendsto_id
  exact (tendsto_exp_atTop.comp hlin).const_mul_atTop hA

theorem income_tendsto_atTop {A₀ σ α N₀ : ℝ}
    (hA : 0 < A₀) (hσ : 0 < σ) (hα : 0 < α) (hN : 0 < N₀) :
    Tendsto (incomePath A₀ σ α N₀) atTop atTop := by
  have hAinf := knowledge_tendsto_atTop (A₀ := A₀) (α := α) (N₀ := N₀) hA hα hN
  exact (tendsto_rpow_atTop hσ).comp hAinf

/-- **Contrast (`η = 0`).** Constant population yields exponential growth of
ideas and income, both tending to `+∞`. Jones (2022), p. 3493. -/
theorem contrast_eta_zero {A₀ σ α N₀ : ℝ}
    (hA : 0 < A₀) (hσ : 0 < σ) (hα : 0 < α) (hN : 0 < N₀) :
    knowledge A₀ α N₀ 0 = A₀ ∧
      (∀ t, deriv (knowledge A₀ α N₀) t / knowledge A₀ α N₀ t =
        α * population N₀ 0 t) ∧
      incomePath A₀ σ α N₀ 0 = income0 A₀ σ ∧
      (∀ t, incomePath A₀ σ α N₀ t =
        income0 A₀ σ * exp (σ * α * N₀ * t)) ∧
      Tendsto (knowledge A₀ α N₀) atTop atTop ∧
      Tendsto (incomePath A₀ σ α N₀) atTop atTop :=
  ⟨knowledge_zero A₀ α N₀,
    fun t => by rw [knowledge_ode hA, population_const],
    incomePath_zero, fun t => incomePath_eq (t := t) hA,
    knowledge_tendsto_atTop hA hα hN,
    income_tendsto_atTop hA hσ hα hN⟩

end JonesEmptyPlanet.Contrast

/-
SPDX-License-Identifier: Unlicense
-/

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

/-
SPDX-License-Identifier: Unlicense
-/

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

/-
SPDX-License-Identifier: Unlicense
-/

/-!
# Bridge from semi-endogenous to endogenous growth

When `λ = 1` and `β → 0⁺`, the Result 2 ideas path and Empty Planet limit
converge to the corresponding Result 1 objects. This is the continuous
passage from the semi-endogenous closed form to the endogenous closed form.
-/

namespace JonesEmptyPlanet.Bridge

open Filter Real Topology
open JonesEmptyPlanet

/-- Result 2 initial ideas growth at `λ = 1`, as a function of `β`. -/
noncomputable def gA0Beta (α N₀ A₀ β : ℝ) : ℝ :=
  Result2.gA0 α N₀ 1 A₀ β

/-- Result 2 ideas path at `λ = 1`. -/
noncomputable def knowledgeBeta (A₀ α N₀ β η t : ℝ) : ℝ :=
  Result2.knowledge A₀ α N₀ 1 β η t

/-- Result 2 Empty Planet ideas limit at `λ = 1`. -/
noncomputable def knowledgeStarBeta (A₀ α N₀ β η : ℝ) : ℝ :=
  Result2.knowledgeStar A₀ α N₀ 1 β η

theorem tendsto_rpow_neg_nhdsGT_zero {A₀ : ℝ} (hA : 0 < A₀) :
    Tendsto (fun β : ℝ => A₀ ^ (-β)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hcont : Continuous fun β : ℝ => A₀ ^ (-β) :=
    (continuous_const_rpow (ne_of_gt hA)).comp continuous_neg
  have h0 : Tendsto (fun β : ℝ => A₀ ^ (-β)) (𝓝 (0 : ℝ)) (𝓝 (A₀ ^ (-(0 : ℝ)))) :=
    hcont.tendsto 0
  have h1 : A₀ ^ (-(0 : ℝ)) = 1 := by simp
  exact (h1 ▸ h0).mono_left nhdsWithin_le_nhds

theorem tendsto_gA0Beta {α N₀ A₀ : ℝ} (hA : 0 < A₀) :
    Tendsto (gA0Beta α N₀ A₀) (𝓝[>] (0 : ℝ)) (𝓝 (Result1.gA0 α N₀)) := by
  have hpow := tendsto_rpow_neg_nhdsGT_zero hA
  have hmul : Tendsto (fun β : ℝ => α * N₀ * A₀ ^ (-β)) (𝓝[>] (0 : ℝ))
      (𝓝 (α * N₀ * 1)) :=
    (hpow.const_mul (α * N₀))
  have hfun : gA0Beta α N₀ A₀ = fun β => α * N₀ * A₀ ^ (-β) := by
    funext β
    simp [gA0Beta, Result2.gA0, rpow_one]
  simpa [hfun, Result1.gA0] using hmul

/-- `(1 + β c(β))^(1/β) → exp c₀` as `β → 0⁺` when `c(β) → c₀`. -/
theorem tendsto_one_add_mul_rpow {c : ℝ → ℝ} {c0 : ℝ}
    (hc : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 c0)) :
    Tendsto (fun β : ℝ => (1 + β * c β) ^ (1 / β)) (𝓝[>] (0 : ℝ))
      (𝓝 (exp c0)) := by
  have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero
  have hcinv : Tendsto (fun x : ℝ => c x⁻¹) atTop (𝓝 c0) :=
    hc.comp hinv
  have hmul : Tendsto (fun x : ℝ => x * (c x⁻¹ / x)) atTop (𝓝 c0) := by
    refine hcinv.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    field_simp [hx]
  have hlim := Real.tendsto_one_add_rpow_exp_of_tendsto hmul
  have hβ : Tendsto (fun β : ℝ => (1 + c (β⁻¹)⁻¹ / β⁻¹) ^ β⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 (exp c0)) :=
    hlim.comp tendsto_inv_nhdsGT_zero
  refine hβ.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβpos
  have hβ0 : β ≠ 0 := ne_of_gt hβpos
  have hinvβ : (β⁻¹)⁻¹ = β := inv_inv β
  simp [hinvβ, one_div]
  field_simp [hβ0]

theorem knowledgeBeta_eq {A₀ α N₀ β η t : ℝ} (hβ : β ≠ 0) (hη : η ≠ 0) :
    knowledgeBeta A₀ α N₀ β η t =
      A₀ * (1 + β * ((gA0Beta α N₀ A₀ β / η) * (1 - exp (-η * t)))) ^
        (1 / β) := by
  have hβ0 : β ≠ 0 := hβ
  have hη0 : η ≠ 0 := hη
  unfold knowledgeBeta Result2.knowledge Result2.phi gA0Beta Result2.gA0
  congr 2
  field_simp [hβ0, hη0]

theorem tendsto_knowledgeBeta {A₀ α N₀ η t : ℝ}
    (hA : 0 < A₀) (hη : 0 < η) :
    Tendsto (fun β => knowledgeBeta A₀ α N₀ β η t) (𝓝[>] (0 : ℝ))
      (𝓝 (Result1.knowledge A₀ α N₀ η t)) := by
  let c : ℝ → ℝ := fun β =>
    (gA0Beta α N₀ A₀ β / η) * (1 - exp (-η * t))
  have hc : Tendsto c (𝓝[>] (0 : ℝ))
      (𝓝 ((Result1.gA0 α N₀ / η) * (1 - exp (-η * t)))) :=
    ((tendsto_gA0Beta (α := α) (N₀ := N₀) hA).div_const η).mul_const
      (1 - exp (-η * t))
  have hpow := tendsto_one_add_mul_rpow hc
  have hmul := hpow.const_mul A₀
  change Tendsto (fun β => knowledgeBeta A₀ α N₀ β η t) (𝓝[>] (0 : ℝ))
    (𝓝 (A₀ * exp ((Result1.gA0 α N₀ / η) * (1 - exp (-η * t)))))
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβpos
  rw [knowledgeBeta_eq (ne_of_gt hβpos) (ne_of_gt hη)]

theorem knowledgeStarBeta_eq {A₀ α N₀ β η : ℝ} (hβ : β ≠ 0) (hη : η ≠ 0) :
    knowledgeStarBeta A₀ α N₀ β η =
      A₀ * (1 + β * (gA0Beta α N₀ A₀ β / η)) ^ (1 / β) := by
  have hβ0 : β ≠ 0 := hβ
  have hη0 : η ≠ 0 := hη
  unfold knowledgeStarBeta Result2.knowledgeStar gA0Beta Result2.gA0
  congr 2
  field_simp [hβ0, hη0]

theorem tendsto_knowledgeStarBeta {A₀ α N₀ η : ℝ}
    (hA : 0 < A₀) (hη : 0 < η) :
    Tendsto (fun β => knowledgeStarBeta A₀ α N₀ β η) (𝓝[>] (0 : ℝ))
      (𝓝 (Result1.knowledgeStar A₀ α N₀ η)) := by
  let c : ℝ → ℝ := fun β => gA0Beta α N₀ A₀ β / η
  have hc : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 (Result1.gA0 α N₀ / η)) :=
    (tendsto_gA0Beta (α := α) (N₀ := N₀) hA).div_const η
  have hpow := tendsto_one_add_mul_rpow hc
  have hmul := hpow.const_mul A₀
  change Tendsto (fun β => knowledgeStarBeta A₀ α N₀ β η) (𝓝[>] (0 : ℝ))
    (𝓝 (A₀ * exp (Result1.gA0 α N₀ / η)))
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβpos
  rw [knowledgeStarBeta_eq (ne_of_gt hβpos) (ne_of_gt hη)]

/-- **Bridge (`λ = 1`, `β → 0⁺`).** Result 2 ideas and Empty Planet limit
converge to the Result 1 objects. -/
theorem beta_to_zero {A₀ α N₀ η t : ℝ}
    (hA : 0 < A₀) (hη : 0 < η) :
    Tendsto (fun β => knowledgeBeta A₀ α N₀ β η t) (𝓝[>] (0 : ℝ))
        (𝓝 (Result1.knowledge A₀ α N₀ η t)) ∧
      Tendsto (fun β => knowledgeStarBeta A₀ α N₀ β η) (𝓝[>] (0 : ℝ))
        (𝓝 (Result1.knowledgeStar A₀ α N₀ η)) :=
  ⟨tendsto_knowledgeBeta hA hη, tendsto_knowledgeStarBeta hA hη⟩

end JonesEmptyPlanet.Bridge

set_option linter.style.longLine false

#print axioms JonesEmptyPlanet.population
#print axioms JonesEmptyPlanet.output
#print axioms JonesEmptyPlanet.income
#print axioms JonesEmptyPlanet.income0
#print axioms JonesEmptyPlanet.population_pos
#print axioms JonesEmptyPlanet.population_zero
#print axioms JonesEmptyPlanet.income_eq_output_div
#print axioms JonesEmptyPlanet.income0_pos
#print axioms JonesEmptyPlanet.income_pos
#print axioms JonesEmptyPlanet.Calculus.eq_of_deriv_eq_zero_Ici
#print axioms JonesEmptyPlanet.Calculus.tendsto_exp_neg_mul_atTop
#print axioms JonesEmptyPlanet.Calculus.hasDerivAt_exp_neg_mul
#print axioms JonesEmptyPlanet.Calculus.strictMonoOn_rpow
#print axioms JonesEmptyPlanet.Result1.gA0
#print axioms JonesEmptyPlanet.Result1.gy0
#print axioms JonesEmptyPlanet.Result1.knowledge
#print axioms JonesEmptyPlanet.Result1.incomePath
#print axioms JonesEmptyPlanet.Result1.knowledgeStar
#print axioms JonesEmptyPlanet.Result1.incomeStar
#print axioms JonesEmptyPlanet.Result1.gA0_pos
#print axioms JonesEmptyPlanet.Result1.gy0_pos
#print axioms JonesEmptyPlanet.Result1.knowledge_pos
#print axioms JonesEmptyPlanet.Result1.knowledge_zero
#print axioms JonesEmptyPlanet.Result1.hasDerivAt_knowledge
#print axioms JonesEmptyPlanet.Result1.knowledge_growthRate
#print axioms JonesEmptyPlanet.Result1.knowledge_ode
#print axioms JonesEmptyPlanet.Result1.knowledge_solves
#print axioms JonesEmptyPlanet.Result1.logIntegrating
#print axioms JonesEmptyPlanet.Result1.hasDerivAt_logIntegrating
#print axioms JonesEmptyPlanet.Result1.knowledge_unique
#print axioms JonesEmptyPlanet.Result1.knowledge_strictMonoOn
#print axioms JonesEmptyPlanet.Result1.knowledge_growth_pos
#print axioms JonesEmptyPlanet.Result1.knowledge_growth_tendsto_zero
#print axioms JonesEmptyPlanet.Result1.knowledge_tendsto_star
#print axioms JonesEmptyPlanet.Result1.incomePath_eq
#print axioms JonesEmptyPlanet.Result1.incomePath_zero
#print axioms JonesEmptyPlanet.Result1.hasDerivAt_incomePath
#print axioms JonesEmptyPlanet.Result1.income_growthRate
#print axioms JonesEmptyPlanet.Result1.income_strictMonoOn
#print axioms JonesEmptyPlanet.Result1.income_growth_pos
#print axioms JonesEmptyPlanet.Result1.income_growth_tendsto_zero
#print axioms JonesEmptyPlanet.Result1.income_tendsto_star
#print axioms JonesEmptyPlanet.Result1.result1
#print axioms JonesEmptyPlanet.Contrast.knowledge
#print axioms JonesEmptyPlanet.Contrast.incomePath
#print axioms JonesEmptyPlanet.Contrast.knowledge_pos
#print axioms JonesEmptyPlanet.Contrast.knowledge_zero
#print axioms JonesEmptyPlanet.Contrast.hasDerivAt_knowledge
#print axioms JonesEmptyPlanet.Contrast.knowledge_ode
#print axioms JonesEmptyPlanet.Contrast.population_const
#print axioms JonesEmptyPlanet.Contrast.knowledge_solves
#print axioms JonesEmptyPlanet.Contrast.incomePath_eq
#print axioms JonesEmptyPlanet.Contrast.incomePath_zero
#print axioms JonesEmptyPlanet.Contrast.knowledge_tendsto_atTop
#print axioms JonesEmptyPlanet.Contrast.income_tendsto_atTop
#print axioms JonesEmptyPlanet.Contrast.contrast_eta_zero
#print axioms JonesEmptyPlanet.Result2.gA0
#print axioms JonesEmptyPlanet.Result2.gy0
#print axioms JonesEmptyPlanet.Result2.gamma
#print axioms JonesEmptyPlanet.Result2.phi
#print axioms JonesEmptyPlanet.Result2.knowledge
#print axioms JonesEmptyPlanet.Result2.incomePath
#print axioms JonesEmptyPlanet.Result2.knowledgeStar
#print axioms JonesEmptyPlanet.Result2.incomeStar
#print axioms JonesEmptyPlanet.Result2.gA0_pos
#print axioms JonesEmptyPlanet.Result2.gy0_pos
#print axioms JonesEmptyPlanet.Result2.gamma_pos
#print axioms JonesEmptyPlanet.Result2.phi_pos
#print axioms JonesEmptyPlanet.Result2.phi_zero
#print axioms JonesEmptyPlanet.Result2.phi_gt_one
#print axioms JonesEmptyPlanet.Result2.hasDerivAt_phi
#print axioms JonesEmptyPlanet.Result2.knowledge_pos
#print axioms JonesEmptyPlanet.Result2.knowledge_zero
#print axioms JonesEmptyPlanet.Result2.hasDerivAt_knowledge
#print axioms JonesEmptyPlanet.Result2.knowledge_growthRate
#print axioms JonesEmptyPlanet.Result2.population_rpow
#print axioms JonesEmptyPlanet.Result2.knowledge_rpow_beta
#print axioms JonesEmptyPlanet.Result2.knowledge_ode
#print axioms JonesEmptyPlanet.Result2.knowledge_solves
#print axioms JonesEmptyPlanet.Result2.powerIntegrating
#print axioms JonesEmptyPlanet.Result2.hasDerivAt_powerIntegrating
#print axioms JonesEmptyPlanet.Result2.knowledge_unique
#print axioms JonesEmptyPlanet.Result2.phi_tendsto_limit
#print axioms JonesEmptyPlanet.Result2.knowledge_tendsto_star
#print axioms JonesEmptyPlanet.Result2.phi_income_form
#print axioms JonesEmptyPlanet.Result2.incomePath_eq
#print axioms JonesEmptyPlanet.Result2.incomePath_eq_gamma
#print axioms JonesEmptyPlanet.Result2.income_tendsto_star
#print axioms JonesEmptyPlanet.Result2.knowledge_strictMonoOn
#print axioms JonesEmptyPlanet.Result2.result2
#print axioms JonesEmptyPlanet.Transition.incomeGrowth
#print axioms JonesEmptyPlanet.Transition.hasDerivAt_incomePath
#print axioms JonesEmptyPlanet.Transition.incomePath_pos
#print axioms JonesEmptyPlanet.Transition.incomeGrowth_eq_phi
#print axioms JonesEmptyPlanet.Transition.incomeGrowth_eq_ratio
#print axioms JonesEmptyPlanet.Transition.incomeGrowth_eq_closed
#print axioms JonesEmptyPlanet.Transition.incomeGrowth_pos
#print axioms JonesEmptyPlanet.Transition.phi_strictMonoOn
#print axioms JonesEmptyPlanet.Transition.incomeGrowth_strictAntiOn
#print axioms JonesEmptyPlanet.Transition.incomeGrowth_lt_frozen
#print axioms JonesEmptyPlanet.Transition.incomeGrowth_tendsto_zero
#print axioms JonesEmptyPlanet.Transition.transition_growth
#print axioms JonesEmptyPlanet.Bridge.gA0Beta
#print axioms JonesEmptyPlanet.Bridge.knowledgeBeta
#print axioms JonesEmptyPlanet.Bridge.knowledgeStarBeta
#print axioms JonesEmptyPlanet.Bridge.tendsto_rpow_neg_nhdsGT_zero
#print axioms JonesEmptyPlanet.Bridge.tendsto_gA0Beta
#print axioms JonesEmptyPlanet.Bridge.tendsto_one_add_mul_rpow
#print axioms JonesEmptyPlanet.Bridge.knowledgeBeta_eq
#print axioms JonesEmptyPlanet.Bridge.tendsto_knowledgeBeta
#print axioms JonesEmptyPlanet.Bridge.knowledgeStarBeta_eq
#print axioms JonesEmptyPlanet.Bridge.tendsto_knowledgeStarBeta
#print axioms JonesEmptyPlanet.Bridge.beta_to_zero
