module

public import DirectTwo.Shift

/-! The outer norm (2.6) of Barroso, arXiv:2612.25339v1, for η = 1/50.
The outer tests are numbered from zero. The estimates below hold for *every*
sequence of such tests. The FPP is only needed for one sequence. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace DirectTwo

structure Test where
  supp : Finset ℕ
  coeff : ℕ → ℝ
  mass : ∑ i ∈ supp, |coeff i| ≤ 2

def Test.eval (h : Test) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑ i ∈ h.supp, h.coeff i * z i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma Test.bound (h : Test) (z : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hz : ∀ i ∈ h.supp, |z i| ≤ r) : |h.eval z| ≤ 2 * r := by
  calc
    _ ≤ ∑ i ∈ h.supp, |h.coeff i * z i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ h.supp, |h.coeff i| * r := Finset.sum_le_sum fun i hi => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz i hi) (abs_nonneg _)
    _ ≤ 2 * r := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right h.mass hr

def β (j : ℕ) : ℝ := (1/2 : ℝ)^j / 100

lemma β_pos (j : ℕ) : 0 < β j := by unfold β; positivity

lemma β_le (j : ℕ) : β j ≤ 1/100 := by
  exact div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)

lemma β_scale (j : ℕ) : β j * 2^j = 1/100 := by
  unfold β
  rw [div_mul_eq_mul_div, ← mul_pow]
  norm_num

lemma β_zero : Tendsto β atTop (𝓝 0) := by
  simpa only [zero_div] using! (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).div_const 100

variable (h : ℕ → Test)

def testNorm (z : NullSeq) (j : ℕ) : ℝ := (1 - β j / 2) * ‖z‖ + β j * |(h j).eval z|

def gauge (z : NullSeq) : ℝ := ⨆ j, testNorm h z j

lemma testNorm_le (z : NullSeq) (j : ℕ) : testNorm h z j ≤ 51/50 * ‖z‖ := by
  have hb := (h j).bound z (norm_nonneg z) (fun i _ => abs_eval_le z i)
  unfold testNorm
  linarith [norm_nonneg z, mul_le_mul_of_nonneg_left hb (β_pos j).le,
    mul_le_mul_of_nonneg_right (β_le j) (norm_nonneg z)]

lemma testNorm_le_gauge (z : NullSeq) (j : ℕ) : testNorm h z j ≤ gauge h z := by
  exact le_ciSup ⟨_, Set.forall_mem_range.mpr (testNorm_le h z)⟩ j

lemma gauge_le (z : NullSeq) : gauge h z ≤ 51/50 * ‖z‖ := ciSup_le (testNorm_le h z)

lemma le_gauge (z : NullSeq) : ‖z‖ ≤ gauge h z := by
  have ht : Tendsto (fun j => (1 - β j / 2) * ‖z‖) atTop (𝓝 ‖z‖) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (β_zero.div_const 2)).mul_const ‖z‖
  refine le_of_tendsto ht (Eventually.of_forall fun j => le_trans ?_ (testNorm_le_gauge h z j))
  exact le_add_of_nonneg_right (mul_nonneg (β_pos j).le (abs_nonneg _))

lemma gauge_smul (a : ℝ) (z : NullSeq) : gauge h (a • z) = ‖a‖ * gauge h z := by
  unfold gauge
  rw [Real.mul_iSup_of_nonneg (norm_nonneg a)]
  congr 1
  funext j
  unfold testNorm
  rw [norm_smul, FunLike.coe_smul, map_smul, smul_eq_mul, abs_mul, Real.norm_eq_abs]
  ring

lemma gauge_add (x y : NullSeq) : gauge h (x + y) ≤ gauge h x + gauge h y := by
  refine ciSup_le fun j => le_trans ?_
    (add_le_add (testNorm_le_gauge h x j) (testNorm_le_gauge h y j))
  unfold testNorm
  rw [FunLike.coe_add, map_add, add_add_add_comm]
  have hb : 0 ≤ 1 - β j / 2 := by linarith [β_le j]
  rw [← mul_add, ← mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_add_le _ _) hb)
    (mul_le_mul_of_nonneg_left (abs_add_le _ _) (β_pos j).le)

lemma gauge_nonneg (z : NullSeq) : 0 ≤ gauge h z := (norm_nonneg z).trans (le_gauge h z)

lemma gauge_zero_iff (z : NullSeq) : gauge h z = 0 ↔ z = 0 := by
  constructor
  · exact fun he => norm_le_zero_iff.mp ((le_gauge h z).trans he.le)
  · rintro rfl
    exact le_antisymm (by simpa using gauge_le h 0) (gauge_nonneg h 0)

/-- A type copy of the usual null sequences, with the new norm. -/
def X (_h : ℕ → Test) := NullSeq

instance : AddCommGroup (X h) := inferInstanceAs (AddCommGroup NullSeq)
instance : Module ℝ (X h) := inferInstanceAs (Module ℝ NullSeq)
instance : Norm (X h) := ⟨gauge h⟩

theorem core : NormedSpace.Core ℝ (X h) where
  norm_nonneg := gauge_nonneg h
  norm_smul := gauge_smul h
  norm_triangle := gauge_add h
  norm_eq_zero_iff := gauge_zero_iff h

instance : NormedAddCommGroup (X h) := .ofCore (core h)
instance : NormedSpace ℝ (X h) := .ofCore (core h)

def embed : NullSeq →ₗ[ℝ] X h where
  toFun z := z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : CompleteSpace (X h) := by
  have anti : AntilipschitzWith 1 (embed h) := by
    refine antilipschitzWith_iff_le_mul_dist.mpr fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
    exact le_gauge h _
  have lip : LipschitzWith 2 (embed h) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (gauge_le h (x-y)).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  have hc := (completeSpace_iff_isComplete_range
    (anti.isUniformInducing lip.uniformContinuous)).mp inferInstance
  have hs : Function.Surjective (embed h) := fun z => ⟨z, rfl⟩
  rw [Set.range_eq_univ.mpr hs] at hc
  exact completeSpace_iff_isComplete_univ.mpr hc

end DirectTwo
