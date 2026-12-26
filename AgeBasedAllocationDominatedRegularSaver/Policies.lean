/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AgeBasedAllocationDominatedRegularSaver.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feasible policies

Bounds on the wealth of a feasible policy, and the feasibility of age-based rules and of the
shifted policy.
-/

@[expose] public section

namespace AgeBasedAllocationDominatedRegularSaver

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Functions of the first returns -/

/-- `f` is a measurable function of the returns `R 0, …, R (n - 1)`. -/
def IsPast {Ω : Type*} (R : ℕ → Ω → ℝ) (n : ℕ) (f : Ω → ℝ) : Prop :=
  ∃ φ : (Fin n → ℝ) → ℝ, Measurable φ ∧ ∀ ω, f ω = φ (fun j => R j.val ω)

variable {Ω : Type*} {c : ℕ → ℝ} {R X : ℕ → Ω → ℝ} {z : ℕ → ℝ} {n : ℕ}

theorem IsPast.const (a : ℝ) : IsPast R n (fun _ => a) :=
  ⟨fun _ => a, measurable_const, fun _ => rfl⟩

theorem IsPast.coord {j : ℕ} (hj : j < n) : IsPast R n (R j) :=
  ⟨fun v => v ⟨j, hj⟩, measurable_pi_apply _, fun _ => rfl⟩

theorem IsPast.comp {f : Ω → ℝ} (hf : IsPast R n f) {F : ℝ → ℝ} (hF : Measurable F) :
    IsPast R n (fun ω => F (f ω)) := by
  obtain ⟨φ, h, e⟩ := hf
  exact ⟨fun v => F (φ v), hF.comp h, fun ω => congrArg F (e ω)⟩

theorem IsPast.add {f g : Ω → ℝ} (hf : IsPast R n f) (hg : IsPast R n g) :
    IsPast R n (fun ω => f ω + g ω) := by
  obtain ⟨φ, h, e⟩ := hf
  obtain ⟨ψ, h', e'⟩ := hg
  exact ⟨fun v => φ v + ψ v, h.add h', fun ω => congrArg₂ (· + ·) (e ω) (e' ω)⟩

theorem IsPast.mul {f g : Ω → ℝ} (hf : IsPast R n f) (hg : IsPast R n g) :
    IsPast R n (fun ω => f ω * g ω) := by
  obtain ⟨φ, h, e⟩ := hf
  obtain ⟨ψ, h', e'⟩ := hg
  exact ⟨fun v => φ v * ψ v, h.mul h', fun ω => congrArg₂ (· * ·) (e ω) (e' ω)⟩

theorem IsPast.congr {f g : Ω → ℝ} (hf : IsPast R n f) (h : ∀ ω, g ω = f ω) : IsPast R n g := by
  obtain ⟨φ, h', e⟩ := hf
  exact ⟨φ, h', fun ω => by rw [h, e]⟩

theorem IsPast.mono {m : ℕ} (hmn : m ≤ n) {f : Ω → ℝ} (hf : IsPast R m f) : IsPast R n f := by
  obtain ⟨φ, h, e⟩ := hf
  exact ⟨fun v => φ (fun j => v (Fin.castLE hmn j)),
    h.comp (Measurable.of_eval fun j => measurable_pi_apply _), fun ω => by rw [e]; rfl⟩

/-- A function of the first returns is measurable for every σ-algebra that makes these returns
measurable. -/
theorem IsPast.measurable {m : MeasurableSpace Ω} {f : Ω → ℝ} (hf : IsPast R n f)
    (hR : ∀ j < n, Measurable (R j)) : Measurable f := by
  obtain ⟨φ, h, e⟩ := hf
  rw [show f = fun ω => φ (fun j => R j.val ω) from funext e]
  exact h.comp (Measurable.of_eval fun j => hR j.val j.isLt)

theorem IsPast.wealth {k : ℕ} (hk : k ≤ n) (hX : ∀ j < k, IsPast R n (X j)) :
    IsPast R n (wealth c R X k) := by
  induction k with
  | zero => exact IsPast.const 0
  | succ k ih =>
    have h := ih (by omega) fun j hj => hX j (by omega)
    exact (h.add (IsPast.const (c k))).add
      ((hX k (by omega)).mul ((IsPast.coord (by omega)).comp (F := fun x => x - 1) (by fun_prop)))

theorem IsPast.balance {k : ℕ} (hk : k ≤ n) (hX : ∀ j < k, IsPast R n (X j)) :
    IsPast R n (balance c R X k) :=
  (IsPast.wealth hk hX).add (IsPast.const (c k))

theorem isPast_ageRule (j : ℕ) : IsPast R j (ageRule c R z j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    exact ((IsPast.balance (c := c) le_rfl fun i hi => (ih i hi).mono hi.le).comp
      (F := fun x => z j * x) (by fun_prop)).congr fun ω => ageRule_apply j ω

/-- The number `e` as a function of the wealth `W_i`. -/
noncomputable def shiftFun (c z : ℕ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ z i * (x + c i) - z (i + 1) * (x + c i + c (i + 1)) then
    (z i * (x + c i) - z (i + 1) * (x + c i + c (i + 1))) / 2
  else -min (-(z i * (x + c i) - z (i + 1) * (x + c i + c (i + 1))) / 2) ((1 - z i) * (x + c i))

theorem measurable_shiftFun (c z : ℕ → ℝ) (i : ℕ) : Measurable (shiftFun c z i) := by
  unfold shiftFun
  refine Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop) ?_
  fun_prop

theorem shiftAmount_eq (i : ℕ) (ω : Ω) :
    shiftAmount c R z i ω = shiftFun c z i (wealth c R (ageRule c R z) i ω) := rfl

theorem isPast_shiftAmount (i : ℕ) : IsPast R i (shiftAmount c R z i) :=
  ((IsPast.wealth le_rfl fun j hj => (isPast_ageRule j).mono hj.le).comp
    (measurable_shiftFun c z i)).congr fun ω => shiftAmount_eq i ω

theorem isPast_shiftPolicy (i j : ℕ) : IsPast R j (shiftPolicy c R z i j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hage : ∀ k, IsPast R k (balance c R (ageRule c R z) k) := fun k =>
      IsPast.balance le_rfl fun l hl => (isPast_ageRule l).mono hl.le
    by_cases h1 : j = i
    · subst h1
      exact (((hage j).comp (F := fun x => z j * x) (by fun_prop)).add
        ((isPast_shiftAmount (c := c) (z := z) j).comp (F := fun x => -x) (by fun_prop))).congr
        fun ω => by rw [shiftPolicy_self]; ring
    by_cases h2 : j = i + 1
    · subst h2
      exact (((hage (i + 1)).comp (F := fun x => z (i + 1) * x) (by fun_prop)).add
        ((isPast_shiftAmount (c := c) (z := z) i).mono (by omega))).congr
        fun ω => shiftPolicy_succ i ω
    exact ((IsPast.balance (c := c) le_rfl fun l hl => (ih l hl).mono hl.le).comp
      (F := fun x => z j * x) (by fun_prop)).congr fun ω => by
        rw [shiftPolicy_apply]; simp [h1, h2]

/-! ### Bounds along one path -/

/-- If `0 ≤ x ≤ B`, one step takes the balance `B` to a wealth between `B * min 1 r` and
`B * max 1 r`, which is nonnegative when `0 ≤ r`. -/
theorem step_bounds {B x r : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ B) :
    B * min 1 r ≤ B + x * (r - 1) ∧ B + x * (r - 1) ≤ B * max 1 r := by
  rcases le_total 1 r with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith

/-- The wealth of a policy that satisfies the constraints on a path with positive returns. -/
theorem wealth_bounds {ω : Ω} (hc : ∀ j < n, 0 < c j) (hR : ∀ j < n, 0 < R j ω)
    (hX : ∀ j < n, 0 ≤ X j ω ∧ X j ω ≤ balance c R X j ω) (k : ℕ) (hk : k ≤ n) :
    0 ≤ wealth c R X k ω ∧ (0 < k → 0 < wealth c R X k ω) ∧
      wealth c R X k ω ≤
        (∑ j ∈ Finset.range k, c j) * ∏ j ∈ Finset.range k, max 1 (R j ω) := by
  induction k with
  | zero => simp [wealth]
  | succ k ih =>
    obtain ⟨h0, -, h2⟩ := ih (by omega)
    have hck := hc k (by omega)
    have hrk := hR k (by omega)
    obtain ⟨hx0, hx1⟩ := hX k (by omega)
    have hB : 0 < balance c R X k ω := by rw [balance_eq]; linarith
    obtain ⟨l, u⟩ := step_bounds (r := R k ω) hx0 hx1
    have hpos : 0 < wealth c R X (k + 1) ω := by
      rw [wealth_succ]
      exact lt_of_lt_of_le (mul_pos hB (lt_min one_pos hrk)) l
    refine ⟨hpos.le, fun _ => hpos, ?_⟩
    rw [wealth_succ, Finset.sum_range_succ, Finset.prod_range_succ]
    refine u.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (le_trans zero_le_one (le_max_left _ _))
    have hP : 1 ≤ ∏ j ∈ Finset.range k, max 1 (R j ω) :=
      Finset.one_le_prod₀ fun j _ => le_max_left _ _
    rw [balance_eq]
    nlinarith

/-- The bounds of the shift at its two dates. -/
theorem shift_bounds {B y w d r e : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ d) (hr : 0 ≤ r) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (he : e = if 0 ≤ y * B - w * (B + d) then (y * B - w * (B + d)) / 2
      else -min (-(y * B - w * (B + d)) / 2) ((1 - y) * B)) :
    (0 ≤ y * B - e ∧ y * B - e ≤ B) ∧
      0 ≤ w * (B * (1 + y * (r - 1)) + d) + e ∧
      w * (B * (1 + y * (r - 1)) + d) + e ≤ B * (1 + y * (r - 1)) + d - e * (r - 1) := by
  have hyB : 0 ≤ y * B := mul_nonneg hy0 hB
  have hyB' : 0 ≤ (1 - y) * B := mul_nonneg (by linarith) hB
  have hB1 : y * B * r ≤ B * (1 + y * (r - 1)) + d := by nlinarith
  have hB1' : (1 - y) * B + d ≤ B * (1 + y * (r - 1)) + d := by
    nlinarith [mul_nonneg hyB hr]
  have hB0 : 0 ≤ B * (1 + y * (r - 1)) + d := by linarith
  have hk : y * B * (1 - w) - (y * B - w * (B + d)) = w * ((1 - y) * B + d) := by ring
  have hp : 0 ≤ w * ((1 - y) * B + d) := mul_nonneg hw0 (by linarith)
  have hq : 0 ≤ y * B * (1 - w) := mul_nonneg hyB (by linarith)
  have hm : (1 - w) * (y * B * r) ≤ (1 - w) * (B * (1 + y * (r - 1)) + d) :=
    mul_le_mul_of_nonneg_left hB1 (by linarith)
  have hm' : w * ((1 - y) * B + d) ≤ w * (B * (1 + y * (r - 1)) + d) :=
    mul_le_mul_of_nonneg_left hB1' hw0
  have hn : 0 ≤ (1 - w) * (B * (1 + y * (r - 1)) + d) := mul_nonneg (by linarith) hB0
  split_ifs at he with h
  · have he0 : 0 ≤ e := by linarith
    have he1 : e ≤ y * B * (1 - w) := by linarith
    have he2 : e * r ≤ y * B * (1 - w) * r := mul_le_mul_of_nonneg_right he1 hr
    refine ⟨⟨by nlinarith, by linarith⟩, by nlinarith [mul_nonneg hw0 hB0], by nlinarith⟩
  · push Not at h
    have h1 := min_le_left (-(y * B - w * (B + d)) / 2) ((1 - y) * B)
    have h2 := min_le_right (-(y * B - w * (B + d)) / 2) ((1 - y) * B)
    have h3 : 0 ≤ min (-(y * B - w * (B + d)) / 2) ((1 - y) * B) :=
      le_min (by linarith) hyB'
    have he0 : e ≤ 0 := by linarith
    have he2 : e * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg he0 hr
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by nlinarith⟩

/-! ### Feasibility -/

variable [MeasurableSpace Ω] {P : Measure Ω}

theorem ae_forall_lt {p : ℕ → Ω → Prop} (h : ∀ j < n, ∀ᵐ ω ∂P, p j ω) :
    ∀ᵐ ω ∂P, ∀ j < n, p j ω := by
  rw [ae_all_iff]
  intro j
  by_cases hj : j < n
  · filter_upwards [h j hj] with ω h _ using h
  · exact Filter.Eventually.of_forall fun ω h => absurd h hj

theorem Feasible.isPast (hX : Feasible P n c R X) {j : ℕ} (hj : j < n) : IsPast R j (X j) :=
  (hX j hj).1

theorem Feasible.constraints (hX : Feasible P n c R X) :
    ∀ᵐ ω ∂P, ∀ j < n, 0 ≤ X j ω ∧ X j ω ≤ balance c R X j ω :=
  ae_forall_lt fun j hj => (hX j hj).2

/-- The wealth of a feasible policy is measurable for every σ-algebra that contains the
returns. -/
theorem Feasible.wealth_isPast (hX : Feasible P n c R X) {k : ℕ} (hk : k ≤ n) :
    IsPast R k (wealth c R X k) :=
  IsPast.wealth le_rfl fun _ hj => (hX.isPast (by omega)).mono hj.le

theorem feasible_ageRule (hc : ∀ i < n, 0 < c i) (hR : ∀ i < n, ∀ᵐ ω ∂P, 0 < R i ω)
    (hz : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1) : Feasible P n c R (ageRule c R z) := by
  intro i hi
  refine ⟨isPast_ageRule i, ?_⟩
  filter_upwards [ae_forall_lt hR] with ω h
  have key : ∀ k ≤ n, 0 ≤ wealth c R (ageRule c R z) k ω := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hc k (by omega)
      have h3 := h k (by omega)
      obtain ⟨h4, h5⟩ := hz k (by omega)
      rw [wealth_ageRule_succ]
      refine mul_nonneg (by linarith) ?_
      nlinarith [mul_nonneg h4 h3.le]
  have hB : 0 ≤ balance c R (ageRule c R z) i ω := by
    rw [balance_eq]; linarith [key i hi.le, hc i hi]
  obtain ⟨h4, h5⟩ := hz i hi
  rw [ageRule_apply]
  exact ⟨mul_nonneg h4 hB, mul_le_of_le_one_left hB h5⟩

theorem feasible_shiftPolicy (hc : ∀ i < n, 0 < c i) (hR : ∀ i < n, ∀ᵐ ω ∂P, 0 < R i ω)
    (hz : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1) {i : ℕ} (hi : i + 1 < n) :
    Feasible P n c R (shiftPolicy c R z i) := by
  have hage := (feasible_ageRule (P := P) hc hR hz).constraints
  suffices h : ∀ᵐ ω ∂P, ∀ j < n, 0 ≤ shiftPolicy c R z i j ω ∧
      shiftPolicy c R z i j ω ≤ balance c R (shiftPolicy c R z i) j ω by
    intro j hj
    refine ⟨isPast_shiftPolicy i j, ?_⟩
    filter_upwards [h] with ω h using h j hj
  filter_upwards [ae_forall_lt hR, hage] with ω hr ha
  have hBage : 0 ≤ balance c R (ageRule c R z) i ω := by
    rw [balance_eq]
    linarith [(wealth_bounds hc hr ha i (by omega)).1, hc i (by omega)]
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := shift_bounds (e := shiftAmount c R z i ω) hBage
    (hc (i + 1) hi).le (hr i (by omega)).le (hz i (by omega)).1 (hz i (by omega)).2
    (hz (i + 1) hi).1 (hz (i + 1) hi).2 rfl
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    by_cases h1 : j < i
    · rw [balance_eq, wealth_shiftPolicy_of_le i j h1.le, shiftPolicy_of_lt i j h1]
      exact ha j hj
    by_cases h2 : j = i
    · subst h2
      rw [balance_eq, wealth_shiftPolicy_of_le j j le_rfl, shiftPolicy_self]
      exact ⟨b1, b2⟩
    by_cases h3 : j = i + 1
    · subst h3
      rw [balance_eq, wealth_shiftPolicy_succ, shiftPolicy_succ, balance_eq, wealth_ageRule_succ]
      rw [balance_eq] at b3 b4
      exact ⟨b3, by linarith⟩
    · have hB : 0 ≤ balance c R (shiftPolicy c R z i) j ω := by
        rw [balance_eq]
        have := (wealth_bounds (n := j) (fun l hl => hc l (by omega)) (fun l hl => hr l (by omega))
          (fun l hl => ih l hl (by omega)) j le_rfl).1
        linarith [hc j hj]
      rw [shiftPolicy_of_ge i j (by omega)]
      exact ⟨mul_nonneg (hz j hj).1 hB, mul_le_of_le_one_left hB (hz j hj).2⟩

end AgeBasedAllocationDominatedRegularSaver
