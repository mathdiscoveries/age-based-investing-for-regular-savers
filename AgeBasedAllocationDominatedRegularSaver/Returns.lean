/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AgeBasedAllocationDominatedRegularSaver.Shift
public import Mathlib.Probability.IdentDistribIndep
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent and exchangeable returns

For independent returns, measurable functions of disjoint sets of dates are independent. For
admissible returns and for returns that satisfy `ExchangeableReturns`, the product of the numbers
`max 1 (R j)` over the `n` dates is integrable, and the joint law does not change when two
consecutive dates are exchanged.
-/

@[expose] public section

namespace AgeBasedAllocationDominatedRegularSaver

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*}

/-- `f` is measurable for every σ-algebra that makes the returns of the dates in `S` measurable, so
it depends only on these returns. -/
def DependsOnDates (R : ℕ → Ω → ℝ) (S : Set ℕ) (f : Ω → ℝ) : Prop :=
  ∀ m : MeasurableSpace Ω, (∀ j ∈ S, Measurable[m] (R j)) → Measurable[m] f

theorem IsPast.dependsOnDates {R : ℕ → Ω → ℝ} {n : ℕ} {f : Ω → ℝ} (h : IsPast R n f) :
    DependsOnDates R (Set.Iio n) f := fun _ hm => h.measurable fun j hj => hm j hj

theorem DependsOnDates.mono {R : ℕ → Ω → ℝ} {S T : Set ℕ} {f : Ω → ℝ} (h : DependsOnDates R S f)
    (hST : S ⊆ T) : DependsOnDates R T f := fun m hm => h m fun j hj => hm j (hST hj)

theorem dependsOnDates_coord {R : ℕ → Ω → ℝ} (i : ℕ) : DependsOnDates R {i} (R i) :=
  fun _ hm => hm i rfl

variable [MeasurableSpace Ω] {P : Measure Ω} {c : ℕ → ℝ} {R X : ℕ → Ω → ℝ} {z : ℕ → ℝ} {n : ℕ}

theorem DependsOnDates.measurable' {S : Set ℕ} {f : Ω → ℝ} (h : DependsOnDates R S f)
    (hm : ∀ i < n, Measurable (R i)) (hS : ∀ j ∈ S, j < n) : Measurable f :=
  h _ fun j hj => hm j (hS j hj)

/-- Functions of disjoint sets of dates are independent. -/
theorem indepFun_of_dates (hm : ∀ i < n, Measurable (R i))
    (hind : iIndepFun (fun (i : Fin n) => R i.val) P) {S T : Set ℕ} (hS : ∀ j ∈ S, j < n)
    (hT : ∀ j ∈ T, j < n) (hST : ∀ j ∈ S, j ∉ T) {f g : Ω → ℝ} (hf : DependsOnDates R S f)
    (hg : DependsOnDates R T g) : IndepFun f g P := by
  have h1 := (iIndepFun_iff_iIndep _ _ _).1 hind
  have h2 := indep_iSup_of_disjoint (S := {i : Fin n | i.val ∈ S}) (T := {i : Fin n | i.val ∈ T})
    (fun i => (hm i.val i.isLt).comap_le) h1
    (Set.disjoint_left.2 fun i hi => hST i.val hi)
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h2 ?_) ?_
  · refine measurable_iff_comap_le.1 (hg _ fun j hj => ?_)
    exact measurable_iff_comap_le.2
      (le_iSup₂ (f := fun (i : Fin n) (_ : i ∈ {i : Fin n | i.val ∈ T}) =>
        MeasurableSpace.comap (R i.val) Real.measurableSpace) ⟨j, hT j hj⟩ hj)
  · refine measurable_iff_comap_le.1 (hf _ fun j hj => ?_)
    exact measurable_iff_comap_le.2
      (le_iSup₂ (f := fun (i : Fin n) (_ : i ∈ {i : Fin n | i.val ∈ S}) =>
        MeasurableSpace.comap (R i.val) Real.measurableSpace) ⟨j, hS j hj⟩ hj)

/-- If independent `f` and `g` satisfy a relation almost surely, then for some value `x` of `f` the
relation holds between `x` and `g` almost surely. -/
theorem exists_section [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : Measurable f)
    (hg : Measurable g) (h : IndepFun f g P) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hae : ∀ᵐ ω ∂P, (f ω, g ω) ∈ S) {A : Set ℝ} (hA : MeasurableSet A)
    (hfA : ∀ᵐ ω ∂P, f ω ∈ A) : ∃ x ∈ A, ∀ᵐ ω ∂P, (x, g ω) ∈ S := by
  have h1 : ∀ᵐ p ∂(P.map f).prod (P.map g), p ∈ S := by
    rw [← h.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
    exact (ae_map_iff (hf.prodMk hg).aemeasurable hS).2 hae
  have h2 := Measure.ae_ae_of_ae_prod h1
  have h3 : ∀ᵐ x ∂P.map f, x ∈ A := (ae_map_iff hf.aemeasurable hA).2 hfA
  obtain ⟨x, h4, h5⟩ := (h2.and h3).exists
  exact ⟨x, h5, ae_of_ae_map hg.aemeasurable h4⟩

/-- Integrals of products over dates. -/
theorem integrable_prod_dates [IsProbabilityMeasure P] (hm : ∀ i < n, Measurable (R i))
    (hind : iIndepFun (fun (i : Fin n) => R i.val) P) {g : ℕ → ℝ → ℝ} (hg : ∀ j, Measurable (g j))
    (hgi : ∀ j < n, Integrable (fun ω => g j (R j ω)) P) {m k : ℕ} (hmk : m ≤ k) (hk : k ≤ n) :
    Integrable (fun ω => ∏ j ∈ Finset.Ico m k, g j (R j ω)) P ∧
      ∫ ω, ∏ j ∈ Finset.Ico m k, g j (R j ω) ∂P =
        ∏ j ∈ Finset.Ico m k, ∫ ω, g j (R j ω) ∂P := by
  induction k, hmk using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hdep : DependsOnDates R (Set.Iio k) (fun ω => ∏ j ∈ Finset.Ico m k, g j (R j ω)) := by
      intro m' hm'
      exact Finset.measurable_fun_prod _ fun j hj =>
        (hg j).comp (hm' j (Finset.mem_Ico.1 hj).2)
    have hdep' : DependsOnDates R {k} (fun ω => g k (R k ω)) := fun m' hm' =>
      (hg k).comp (hm' k rfl)
    have hi : IndepFun (fun ω => ∏ j ∈ Finset.Ico m k, g j (R j ω)) (fun ω => g k (R k ω)) P :=
      indepFun_of_dates hm hind (fun j hj => lt_trans hj (by omega))
        (fun j hj => by rw [Set.mem_singleton_iff.1 hj]; omega)
        (fun j hj hj' => by rw [Set.mem_singleton_iff.1 hj'] at hj; exact absurd hj (lt_irrefl k))
        hdep hdep'
    simp only [Finset.prod_Ico_succ_top hmk]
    refine ⟨hi.integrable_mul h1 (hgi k (by omega)), ?_⟩
    rw [hi.integral_fun_mul_eq_mul_integral h1.1 (hgi k (by omega)).1, h2]

/-! ### Exchangeable laws -/

/-- An exchangeable law does not change when two consecutive dates are exchanged. -/
theorem swap_law (h : ∀ σ : Equiv.Perm (Fin n),
      P.map (fun ω (i : Fin n) => R (σ i).val ω) = P.map (fun ω (i : Fin n) => R i.val ω))
    {i : ℕ} (hi : i + 1 < n) :
    P.map (fun ω (j : Fin n) => swapReturns R i j.val ω) =
      P.map (fun ω (j : Fin n) => R j.val ω) := by
  rw [← h (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩)]
  congr 1
  funext ω j
  rw [swapReturns, ← Fin.val_injective.swap_apply]

theorem ExchangeableReturns.identDistrib (hR : ExchangeableReturns P n R) {i : ℕ} (hi : i < n) :
    IdentDistrib (R i) (R 0) P P := by
  have h := hR.exchangeable (Equiv.swap ⟨0, by omega⟩ ⟨i, hi⟩)
  have hD : IdentDistrib
      (fun ω (j : Fin n) => R (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨i, hi⟩ j).val ω)
      (fun ω (j : Fin n) => R j.val ω) P P :=
    ⟨(Measurable.of_eval fun j : Fin n => hR.measurable _ (Fin.isLt _)).aemeasurable,
      (Measurable.of_eval fun j : Fin n => hR.measurable _ j.isLt).aemeasurable, h⟩
  have h2 := hD.comp (u := fun v => v ⟨0, by omega⟩) (measurable_pi_apply _)
  have e : ((fun v : Fin n → ℝ => v ⟨0, by omega⟩) ∘
      fun ω (j : Fin n) => R (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨i, hi⟩ j).val ω) = R i := by
    funext ω
    simp
  rw [e] at h2
  exact h2

/-- For exchangeable returns with a finite `n`-th moment, the product of the numbers `max 1 (R j)`
is integrable. -/
theorem ExchangeableReturns.integrable_prod [IsProbabilityMeasure P]
    (hR : ExchangeableReturns P n R) :
    Integrable (fun ω => ∏ j ∈ Finset.range n, max 1 (R j ω)) P := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp
  have h1 : ∀ j < n, Integrable (fun ω => R j ω ^ n) P := fun j hj =>
    ((hR.identDistrib hj).pow (n := n)).integrable_iff.2 hR.integrable_pow
  have h2 : Integrable (fun ω => ∑ j ∈ Finset.range n, (1 + R j ω ^ n)) P :=
    integrable_finsetSum _ fun j hj =>
      (integrable_const _).add (h1 j (Finset.mem_range.1 hj))
  refine h2.mono' ?_ ?_
  · exact (Finset.measurable_fun_prod _ fun j hj =>
      measurable_const.max (hR.measurable j (Finset.mem_range.1 hj))).aestronglyMeasurable
  · filter_upwards [ae_forall_lt hR.positive] with ω h
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ => le_trans zero_le_one (le_max_left _ _))]
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.range n) (fun j => max 1 (R j ω))
      ⟨0, Finset.mem_range.2 h0⟩
    have h3 : ∏ j ∈ Finset.range n, max 1 (R j ω) ≤ (max 1 (R m ω)) ^ n := by
      calc _ ≤ ∏ _j ∈ Finset.range n, max 1 (R m ω) :=
            Finset.prod_le_prod₀ (fun j _ => le_trans zero_le_one (le_max_left _ _)) hmax
        _ = _ := by simp
    have h4 : (max 1 (R m ω)) ^ n ≤ 1 + R m ω ^ n := by
      have hp := h m (Finset.mem_range.1 hm)
      have hp' : 0 < R m ω ^ n := by positivity
      rcases le_total 1 (R m ω) with h5 | h5
      · rw [max_eq_right h5]; linarith
      · rw [max_eq_left h5, one_pow]; linarith
    refine h3.trans (h4.trans ?_)
    refine Finset.single_le_sum (f := fun j => 1 + R j ω ^ n) (fun j hj => ?_) hm
    have hp := h j (Finset.mem_range.1 hj)
    positivity

/-! ### Independent, identically distributed returns -/

theorem AdmissibleReturns.exchangeable (hR : AdmissibleReturns P n R) (σ : Equiv.Perm (Fin n)) :
    P.map (fun ω (i : Fin n) => R (σ i).val ω) = P.map (fun ω (i : Fin n) => R i.val ω) :=
  (IdentDistrib.pi (X := fun i : Fin n => R (σ i).val) (Y := fun i : Fin n => R i.val)
    (fun i => (hR.identical _ (σ i).isLt).trans (hR.identical _ i.isLt).symm)
    (hR.independent.precomp (g := σ) σ.injective) hR.independent).map_eq

theorem AdmissibleReturns.integrable_return (hR : AdmissibleReturns P n R) {i : ℕ} (hi : i < n) :
    Integrable (R i) P := (hR.identical i hi).integrable_iff.2 hR.integrable

theorem AdmissibleReturns.integrable_prod [IsProbabilityMeasure P]
    (hR : AdmissibleReturns P n R) :
    Integrable (fun ω => ∏ j ∈ Finset.range n, max 1 (R j ω)) P := by
  have h := (integrable_prod_dates hR.measurable hR.independent (g := fun _ x => max 1 x)
    (fun _ => measurable_const.max measurable_id)
    (fun j hj => (integrable_const (1 : ℝ)).sup (hR.integrable_return hj)) (Nat.zero_le n)
    le_rfl).1
  simpa only [Finset.range_eq_Ico] using h

/-- Two returns of different dates differ with positive probability. -/
theorem AdmissibleReturns.differ [IsProbabilityMeasure P] (hR : AdmissibleReturns P n R)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) : 0 < P {ω | R i ω ≠ R j ω} := by
  rw [pos_iff_ne_zero]
  intro h0
  have h1 : ∀ᵐ ω ∂P, (R i ω, R j ω) ∈ {p : ℝ × ℝ | p.1 = p.2} := by
    rw [ae_iff]; exact h0
  have h2 : IndepFun (R i) (R j) P :=
    indepFun_of_dates hR.measurable hR.independent (S := {i}) (T := {j})
      (fun k hk => by rw [Set.mem_singleton_iff.1 hk]; exact hi)
      (fun k hk => by rw [Set.mem_singleton_iff.1 hk]; exact hj)
      (fun k hk hk' => hij ((Set.mem_singleton_iff.1 hk).symm.trans (Set.mem_singleton_iff.1 hk')))
      (dependsOnDates_coord i) (dependsOnDates_coord j)
  obtain ⟨x, -, hx⟩ := exists_section (hR.measurable i hi) (hR.measurable j hj) h2
    (measurableSet_eq_fun measurable_fst measurable_snd) h1 MeasurableSet.univ
    (Filter.Eventually.of_forall fun _ => trivial)
  refine hR.not_constant x ?_
  have h3 := (hR.identical j hj).ae_snd (p := fun y => y = x) (measurableSet_singleton x)
    (hx.mono fun ω h => (Eq.symm h : R j ω = x))
  exact h3

/-- A function of the earlier returns that is nonnegative whenever the return of date `i` is a loss
is nonnegative almost surely. -/
theorem AdmissibleReturns.nonneg_of_loss (hR : AdmissibleReturns P n R)
    {i : ℕ} (hi : i < n) {f : Ω → ℝ} (hf : IsPast R i f)
    (h : ∀ᵐ ω ∂P, R i ω < 1 → 0 ≤ f ω) : ∀ᵐ ω ∂P, 0 ≤ f ω := by
  have hind : IndepFun f (R i) P :=
    indepFun_of_dates hR.measurable hR.independent (S := Set.Iio i) (T := {i})
      (fun k hk => lt_trans hk hi) (fun k hk => by rw [Set.mem_singleton_iff.1 hk]; exact hi)
      (fun k hk hk' => by rw [Set.mem_singleton_iff.1 hk'] at hk; exact absurd hk (lt_irrefl i))
      hf.dependsOnDates (dependsOnDates_coord i)
  have h1 := hind.measure_inter_preimage_eq_mul (Set.Iio 0) (Set.Iio 1) measurableSet_Iio
    measurableSet_Iio
  have h2 : P (f ⁻¹' Set.Iio 0 ∩ R i ⁻¹' Set.Iio 1) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h)
    rintro ω ⟨h3, h4⟩ h5
    exact absurd (h5 h4) (not_le.2 h3)
  have h3 : P (R i ⁻¹' Set.Iio 1) ≠ 0 := by
    rw [(hR.identical i hi).measure_mem_eq measurableSet_Iio]
    exact hR.loss_possible.ne'
  rw [h2] at h1
  have h4 := (mul_eq_zero.1 h1.symm).resolve_right h3
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) h4
  exact not_le.1 hω

/-! ### Theorem 2 for admissible returns -/

theorem AdmissibleReturns.shift_dominates [IsProbabilityMeasure P] (hR : AdmissibleReturns P n R)
    (hc : ∀ i < n, 0 < c i) (hz : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1) {i : ℕ} (hi : i + 1 < n)
    (hev : 0 < P {ω | shiftAmount c R z i ω ≠ 0}) :
    Dominates P (wealth c R (shiftPolicy c R z i) n) (wealth c R (ageRule c R z) n) := by
  refine (shift_dominates_of_swap hc hR.measurable hR.positive hz hi
    (swap_law hR.exchangeable hi) hR.integrable_prod).2.2 ?_
  have hdep : DependsOnDates R {i, i + 1} (fun ω => R i ω - R (i + 1) ω) := fun m hm =>
    (hm i (by simp)).sub (hm (i + 1) (by simp))
  have hind : IndepFun (shiftAmount c R z i) (fun ω => R i ω - R (i + 1) ω) P :=
    indepFun_of_dates hR.measurable hR.independent (S := Set.Iio i) (T := {i, i + 1})
      (fun k hk => lt_trans hk (by omega))
      (fun k hk => by rcases hk with hk | hk <;> rw [hk] <;> omega)
      (fun k hk hk' => by
        have h1 : k < i := hk
        rcases hk' with h | h
        · omega
        · have : k = i + 1 := h
          omega)
      (isPast_shiftAmount i).dependsOnDates hdep
  have h1 := hind.measure_inter_preimage_eq_mul {0}ᶜ {0}ᶜ (measurableSet_singleton _).compl
    (measurableSet_singleton _).compl
  have h2 := hR.differ (i := i) (j := i + 1) (by omega) hi (by omega)
  have h3 : {ω | shiftAmount c R z i ω ≠ 0 ∧ R i ω ≠ R (i + 1) ω} =
      shiftAmount c R z i ⁻¹' {0}ᶜ ∩ (fun ω => R i ω - R (i + 1) ω) ⁻¹' {0}ᶜ := by
    ext ω; simp [sub_eq_zero]
  have h4 : {ω | R i ω ≠ R (i + 1) ω} = (fun ω => R i ω - R (i + 1) ω) ⁻¹' {0}ᶜ := by
    ext ω; simp [sub_eq_zero]
  rw [h3, h1]
  rw [h4] at h2
  exact ENNReal.mul_pos hev.ne' h2.ne'

end AgeBasedAllocationDominatedRegularSaver
