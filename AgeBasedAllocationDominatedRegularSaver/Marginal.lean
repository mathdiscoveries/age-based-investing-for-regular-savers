/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AgeBasedAllocationDominatedRegularSaver.Utility
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supporting utilities

For `γ > 0` there is a utility with marginal utility `x ^ (-γ)`. Let the return `R` be
almost surely positive and integrable, with mean above `1` and `P(R < 1) > 0`. Then for every stock
share `w` in `(0, 1)` some `γ > 0` makes the mean of `(R - 1) (1 + w (R - 1)) ^ (-γ)` equal to `0`.
-/

@[expose] public section

namespace AgeBasedAllocationDominatedRegularSaver

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ### Power utilities -/

/-- A utility on the positive half-line with derivative `x ^ (-γ)`. -/
theorem exists_power_utility (γ : ℝ) :
    ∃ U : ℝ → ℝ, ∀ x, 0 < x → HasDerivAt U (x ^ (-γ)) x := by
  by_cases h : γ = 1
  · refine ⟨Real.log, fun x hx => ?_⟩
    rw [h, Real.rpow_neg_one]
    exact Real.hasDerivAt_log hx.ne'
  · have h' : 1 - γ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    refine ⟨fun x => x ^ (1 - γ) / (1 - γ), fun x hx => ?_⟩
    have h1 := (Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hx.ne')).div_const (1 - γ)
    have e : (1 - γ) * x ^ (1 - γ - 1) / (1 - γ) = x ^ (-γ) := by
      rw [mul_div_assoc, mul_div_cancel₀ _ h', show 1 - γ - 1 = -γ by ring]
    rwa [e] at h1

variable {U : ℝ → ℝ} {γ : ℝ}

/-- The graph lies strictly below its tangents. -/
theorem tangent_lt (hγ : 0 < γ) (hU : ∀ x, 0 < x → HasDerivAt U (x ^ (-γ)) x) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hne : y ≠ x) : U y < U x + x ^ (-γ) * (y - x) := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨t, ⟨h1, h2⟩, h3⟩ := exists_hasDerivAt_eq_slope U (fun t => t ^ (-γ)) h
      (fun t ht => (hU t (lt_of_lt_of_le hy ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => hU t (lt_trans hy ht.1))
    have h4 : x ^ (-γ) < t ^ (-γ) :=
      Real.rpow_lt_rpow_of_neg (lt_trans hy h1) h2 (by linarith)
    rw [eq_div_iff (by linarith)] at h3
    nlinarith
  · obtain ⟨t, ⟨h1, h2⟩, h3⟩ := exists_hasDerivAt_eq_slope U (fun t => t ^ (-γ)) h
      (fun t ht => (hU t (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => hU t (lt_trans hx ht.1))
    have h4 : t ^ (-γ) < x ^ (-γ) := Real.rpow_lt_rpow_of_neg hx h1 (by linarith)
    rw [eq_div_iff (by linarith)] at h3
    nlinarith

theorem tangent_le (hγ : 0 < γ) (hU : ∀ x, 0 < x → HasDerivAt U (x ^ (-γ)) x) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) : U y ≤ U x + x ^ (-γ) * (y - x) := by
  rcases eq_or_ne y x with h | h
  · rw [h]; simp
  · exact (tangent_lt hγ hU hx hy h).le

theorem power_monotoneOn (hγ : 0 < γ) (hU : ∀ x, 0 < x → HasDerivAt U (x ^ (-γ)) x) :
    MonotoneOn U (Set.Ioi 0) := by
  intro x hx y hy hxy
  have h := tangent_le hγ hU (x := y) (y := x) hy hx
  have h1 : 0 ≤ y ^ (-γ) := Real.rpow_nonneg (le_of_lt hy) _
  nlinarith

theorem power_concaveOn (hγ : 0 < γ) (hU : ∀ x, 0 < x → HasDerivAt U (x ^ (-γ)) x) :
    ConcaveOn ℝ (Set.Ioi 0) U := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hp : a • x + b • y ∈ Set.Ioi (0 : ℝ) := convex_Ioi (0 : ℝ) hx hy ha hb hab
  have h1 := tangent_le hγ hU hp hx
  have h2 := tangent_le hγ hU hp hy
  simp only [smul_eq_mul] at h1 h2 hp ⊢
  set p := a * x + b * y with hpdef
  set d := p ^ (-γ)
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  have h4 := mul_le_mul_of_nonneg_left h2 hb
  have h5 : a * (U p + d * (x - p)) + b * (U p + d * (y - p)) = U p := by
    have : a * (U p + d * (x - p)) + b * (U p + d * (y - p)) =
        (a + b) * U p + d * ((a * x + b * y) - (a + b) * p) := by ring
    rw [this, hab, ← hpdef]
    ring
  linarith

/-! ### The marginal value of the stock -/

/-- The marginal value `(r - 1) (1 + w (r - 1)) ^ (-γ)` of the stock for a share `w`. -/
noncomputable def marginal (w γ r : ℝ) : ℝ := (r - 1) * (1 + w * (r - 1)) ^ (-γ)

theorem measurable_marginal (w γ : ℝ) : Measurable (marginal w γ) := by
  unfold marginal
  fun_prop

theorem marginal_abs_le {w γ Γ r : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (hγ : 0 ≤ γ) (hΓ : γ ≤ Γ)
    (hr : 0 < r) : |marginal w γ r| ≤ (|r| + 1) * (1 - w) ^ (-Γ) := by
  have h1 : 1 - w ≤ 1 + w * (r - 1) := by nlinarith
  have h2 : 0 < 1 - w := by linarith
  have h3 : (1 + w * (r - 1)) ^ (-γ) ≤ (1 - w) ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos h2 h1 (by linarith)
  have h4 : (1 - w) ^ (-γ) ≤ (1 - w) ^ (-Γ) :=
    Real.rpow_le_rpow_of_exponent_ge h2 (by linarith) (by linarith)
  have h5 : 0 ≤ (1 + w * (r - 1)) ^ (-γ) := Real.rpow_nonneg (by linarith) _
  rw [marginal, abs_mul, abs_of_nonneg h5]
  refine mul_le_mul ?_ (h3.trans h4) h5 (by positivity)
  have := abs_sub r 1
  rwa [abs_one] at this

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}

theorem integrable_marginal [IsFiniteMeasure P] (hY : Measurable Y) (hi : Integrable Y P)
    (hpos : ∀ᵐ ω ∂P, 0 < Y ω) {w γ : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (hγ : 0 ≤ γ) :
    Integrable (fun ω => marginal w γ (Y ω)) P := by
  refine ((hi.abs.add (integrable_const 1)).mul_const ((1 - w) ^ (-γ))).mono'
    ((measurable_marginal w γ).comp hY).aestronglyMeasurable ?_
  filter_upwards [hpos] with ω h
  exact marginal_abs_le hw0 hw1 hγ le_rfl h

/-- A variable that can be below `1` is below some `1 - ε` with positive probability. -/
theorem exists_loss_level (h : 0 < P {ω | Y ω < 1}) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < P {ω | Y ω ≤ 1 - ε} := by
  by_contra hcon
  push Not at hcon
  refine h.ne' (measure_mono_null (t := ⋃ m : ℕ, {ω | Y ω ≤ 1 - 1 / ((m : ℝ) + 1)}) ?_ ?_)
  · intro ω hω
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (hω : Y ω < 1))
    exact Set.mem_iUnion.2 ⟨m, by change Y ω ≤ _; linarith⟩
  · refine measure_iUnion_null fun m => ?_
    refine le_antisymm (hcon _ (by positivity) ?_) bot_le
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- Let the return be almost surely positive and integrable, with mean above `1` and a positive
probability of being below `1`, and let `w` lie in `(0, 1)`. Some `γ > 0` makes the mean marginal
value of the stock `0`. -/
theorem exists_exponent [IsProbabilityMeasure P] (hY : Measurable Y) (hi : Integrable Y P)
    (hpos : ∀ᵐ ω ∂P, 0 < Y ω) (hmean : 1 < ∫ ω, Y ω ∂P) (hloss : 0 < P {ω | Y ω < 1}) {w : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) : ∃ γ, 0 < γ ∧ ∫ ω, marginal w γ (Y ω) ∂P = 0 := by
  -- at `γ = 0` the mean is positive
  have h0 : 0 < ∫ ω, marginal w 0 (Y ω) ∂P := by
    have e : ∀ ω, marginal w 0 (Y ω) = Y ω - 1 := fun ω => by simp [marginal]
    rw [integral_congr_ae (Eventually.of_forall e), integral_sub hi (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    linarith
  -- for a large `γ` it is negative
  obtain ⟨ε, hε0, hε1, hA⟩ := exists_loss_level hloss
  set A : Set Ω := {ω | Y ω ≤ 1 - ε}
  have hAm : MeasurableSet A := measurableSet_le hY measurable_const
  have hp : 0 < P.real A := ENNReal.toReal_pos hA.ne' (measure_ne_top _ _)
  have hq0 : 0 < 1 - w * ε := by nlinarith
  have hq1 : 1 < (1 - w * ε)⁻¹ := (one_lt_inv₀ hq0).2 (by nlinarith [mul_pos hw0 hε0])
  have hiabs : Integrable (fun ω => |Y ω - 1|) P := (hi.sub (integrable_const 1)).abs
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((∫ ω, |Y ω - 1| ∂P) / (ε * P.real A)) hq1
  have hbound : ∀ᵐ ω ∂P, marginal w N (Y ω) ≤
      |Y ω - 1| - A.indicator (fun _ => ε * (1 - w * ε)⁻¹ ^ N) ω := by
    filter_upwards [hpos] with ω h
    have hG : 0 < 1 + w * (Y ω - 1) := by nlinarith [mul_pos hw0 h]
    have hpow : (1 + w * (Y ω - 1)) ^ (-(N : ℝ)) = (1 + w * (Y ω - 1))⁻¹ ^ N := by
      rw [Real.rpow_neg hG.le, Real.rpow_natCast, inv_pow]
    rw [marginal, hpow]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      have h1 : Y ω ≤ 1 - ε := hω
      have h2 : (1 - w * ε)⁻¹ ^ N ≤ (1 + w * (Y ω - 1))⁻¹ ^ N := by
        refine pow_le_pow_left₀ (inv_nonneg.2 hq0.le) ?_ N
        exact inv_anti₀ hG (by nlinarith)
      have h3 : 0 < (1 - w * ε)⁻¹ ^ N := pow_pos (inv_pos.2 hq0) N
      have h4 := abs_nonneg (Y ω - 1)
      nlinarith
    · rw [Set.indicator_of_notMem hω, sub_zero]
      rcases le_total 1 (Y ω) with h1 | h1
      · rw [abs_of_nonneg (by linarith)]
        refine mul_le_of_le_one_right (by linarith) ?_
        refine pow_le_one₀ (inv_nonneg.2 hG.le) (inv_le_one_of_one_le₀ ?_)
        nlinarith
      · refine le_trans ?_ (abs_nonneg _)
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg (inv_nonneg.2 hG.le) N)
  have hiA : Integrable (A.indicator fun _ => ε * (1 - w * ε)⁻¹ ^ N) P :=
    (integrable_const _).indicator hAm
  have hN' : ∫ ω, marginal w N (Y ω) ∂P < 0 := by
    have h1 := integral_mono_ae (integrable_marginal hY hi hpos hw0.le hw1 (Nat.cast_nonneg N))
      (hiabs.sub hiA) hbound
    have h2 : ∫ ω, |Y ω - 1| - A.indicator (fun _ => ε * (1 - w * ε)⁻¹ ^ N) ω ∂P =
        ∫ ω, |Y ω - 1| ∂P - P.real A * (ε * (1 - w * ε)⁻¹ ^ N) := by
      rw [integral_sub hiabs hiA, integral_indicator_const _ hAm, smul_eq_mul]
    rw [div_lt_iff₀ (mul_pos hε0 hp)] at hN
    refine lt_of_le_of_lt (h1.trans (le_of_eq h2)) ?_
    nlinarith
  -- the mean is continuous in `γ`
  have hcont : ContinuousOn (fun γ => ∫ ω, marginal w γ (Y ω) ∂P) (Set.Icc 0 (N : ℝ)) := by
    refine continuousOn_of_dominated (bound := fun ω => (|Y ω| + 1) * (1 - w) ^ (-(N : ℝ)))
      (fun γ _ => ((measurable_marginal w γ).comp hY).aestronglyMeasurable) (fun γ hγ => ?_)
      ((hi.abs.add (integrable_const 1)).mul_const _) ?_
    · filter_upwards [hpos] with ω h
      exact marginal_abs_le hw0.le hw1 hγ.1 hγ.2 h
    · filter_upwards [hpos] with ω h
      have hG : 0 < 1 + w * (Y ω - 1) := by nlinarith [mul_pos hw0 h]
      unfold marginal
      exact (continuous_const.mul
        (Real.continuous_const_rpow hG.ne' |>.comp continuous_neg)).continuousOn
  obtain ⟨γ, hγ, h1⟩ := intermediate_value_Icc' (Nat.cast_nonneg N) hcont ⟨hN'.le, h0.le⟩
  refine ⟨γ, lt_of_le_of_ne hγ.1 fun h2 => ?_, h1⟩
  rw [← h2] at h1
  exact h0.ne' h1

end AgeBasedAllocationDominatedRegularSaver
