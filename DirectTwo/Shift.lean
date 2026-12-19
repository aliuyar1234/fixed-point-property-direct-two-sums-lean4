module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-! The affine shift on an embedded ball of real c₀. -/

@[expose] public section
noncomputable section
open Filter Topology Metric
open scoped ZeroAtInfty
namespace DirectTwo

/-- Full FPP: norm closedness, with no compactness hypothesis. -/
def FullFPP (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ C : Set E, C.Nonempty → IsClosed C → Bornology.IsBounded C → Convex ℝ C →
    ∀ T : C → C, (∀ x y, dist (T x) (T y) ≤ dist x y) → ∃ x, T x = x

abbrev NullSeq := C₀(ℕ, ℝ)

lemma abs_eval_le (x : NullSeq) (i : ℕ) : |x i| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact BoundedContinuousFunction.norm_coe_le_norm x.toBCF i

lemma sup_le {x : NullSeq} {b : ℝ} (h : ∀ i, |x i| ≤ b) : ‖x‖ ≤ b := by
  apply (BoundedContinuousFunction.norm_le_of_nonempty (f := x.toBCF)).2
  simpa only [Real.norm_eq_abs, ZeroAtInftyContinuousMap.toBCF_apply] using h

lemma null_limit (x : NullSeq) : Tendsto x atTop (𝓝 0) := by
  simpa only [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using zero_at_infty x

def prepend (a : ℝ) (x : NullSeq) : NullSeq where
  toFun := fun i => Nat.casesOn i a (fun k => x k)
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    exact (tendsto_add_atTop_iff_nat 1).mp (null_limit x)

@[simp] lemma prepend_zero (a : ℝ) (x : NullSeq) : prepend a x 0 = a := rfl
@[simp] lemma prepend_succ (a : ℝ) (x : NullSeq) (i : ℕ) : prepend a x (i+1) = x i := rfl

lemma prepend_sub (x y : NullSeq) : prepend 1 x - prepend 1 y = prepend 0 (x - y) := by
  ext i
  cases i <;> simp

lemma shift_norm (x : NullSeq) : ‖prepend 0 x‖ = ‖x‖ := by
  apply le_antisymm <;> apply sup_le
  · rintro (_|i)
    · simp
    · exact abs_eval_le x i
  · exact fun i => abs_eval_le (prepend 0 x) (i+1)

lemma prepend_mem {x : NullSeq} (hx : x ∈ closedBall (0 : NullSeq) 1) :
    prepend 1 x ∈ closedBall (0 : NullSeq) 1 := by
  rw [mem_closedBall_zero_iff] at hx ⊢
  apply sup_le
  rintro (_|i)
  · simp
  · exact (abs_eval_le x i).trans hx

lemma prepend_ne (x : NullSeq) : prepend 1 x ≠ x := by
  intro h
  have he : (x : ℕ → ℝ) = fun _ => 1 := by
    funext i
    induction i with
    | zero => exact (congrArg (fun z : NullSeq => z 0) h).symm
    | succ i ih => exact (congrArg (fun z : NullSeq => z (i+1)) h).symm.trans ih
  have ht := null_limit x
  rw [he] at ht
  exact zero_ne_one (tendsto_nhds_unique ht tendsto_const_nhds)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded-below linear embedding for which the right shift decreases distances
produces a fixed-point-free self-map of a norm-closed bounded convex subset. -/
theorem shift_obstruction (A : NullSeq →ₗ[ℝ] E)
    (lo : ∀ x, ‖x‖ ≤ ‖A x‖) (hi : ∀ x, ‖A x‖ ≤ 2 * ‖x‖)
    (shift : ∀ x, x ≠ 0 → ‖A (prepend 0 x)‖ < ‖A x‖) : ¬ FullFPP E := by
  have anti : AntilipschitzWith 1 A := by
    refine antilipschitzWith_iff_le_mul_dist.mpr fun x y => ?_
    simpa [dist_eq_norm, map_sub] using lo (x - y)
  have lip : LipschitzWith 2 A := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [dist_eq_norm, map_sub] using hi (x - y)
  let B := closedBall (0 : NullSeq) 1
  let C := A '' B
  let e : B ≃ C := Equiv.Set.image A B anti.injective
  let f : B → B := fun x => ⟨prepend 1 x.val, prepend_mem x.property⟩
  let T : C → C := fun x => e (f (e.symm x))
  have strict (x y : C) (h : x ≠ y) : dist (T x) (T y) < dist x y := by
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    simp only [T, Equiv.symm_apply_apply]
    change dist (A (prepend 1 x.val)) (A (prepend 1 y.val)) < dist (A x.val) (A y.val)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, prepend_sub]
    exact shift _ (sub_ne_zero.mpr fun he => h (congrArg e (Subtype.ext he)))
  intro hfpp
  obtain ⟨z, hz⟩ := hfpp C
    ⟨A 0, 0, mem_closedBall_self zero_le_one, rfl⟩
    ((anti.isClosedEmbedding lip.uniformContinuous).isClosedMap B isClosed_closedBall)
    (lip.isBounded_image isBounded_closedBall)
    ((convex_closedBall _ _).linear_image A) T
    (by
      intro x y
      by_cases h : x = y
      · simp [h]
      · exact (strict x y h).le)
  obtain ⟨x, rfl⟩ := e.surjective z
  simp only [T, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at hz
  exact prepend_ne x.val (congrArg Subtype.val hz)

end DirectTwo
