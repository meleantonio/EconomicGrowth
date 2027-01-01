/-
SPDX-License-Identifier: Unlicense
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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
