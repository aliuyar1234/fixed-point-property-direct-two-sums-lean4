module

public import DirectTwo.Sparse
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! A second component in an arbitrary infinite-dimensional Banach space.
Only the later vectors need to be killed by each norming functional. -/

@[expose] public section
noncomputable section
namespace DirectTwo

structure Triangular (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  v : ℕ → Y
  φ : ℕ → StrongDual ℝ Y
  unit : ∀ i, ‖v i‖ = 1
  norm : ∀ i, ‖φ i‖ = 1
  diag : ∀ i, φ i (v i) = 1
  kill : ∀ i j, i < j → φ i (v j) = 0

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma triangular_exists (hy : ¬ FiniteDimensional ℝ Y) : Nonempty (Triangular Y) := by
  let P := fun p : Y × StrongDual ℝ Y => ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ p.2 p.1 = 1
  let r := fun p q : Y × StrongDual ℝ Y => p.2 q.1 = 0
  have step (s : Finset (Y × StrongDual ℝ Y)) (_ : ∀ p ∈ s, P p) :
      ∃ q, P q ∧ ∀ p ∈ s, r p q := by
    let L : Y →ₗ[ℝ] (s → ℝ) := LinearMap.pi fun p => p.val.2.toLinearMap
    have hk : L.ker ≠ ⊥ := fun h => hy (FiniteDimensional.of_injective L (LinearMap.ker_eq_bot.mp h))
    obtain ⟨x,hx,h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    let y := ‖x‖⁻¹ • x
    have hu : ‖y‖ = 1 := by
      unfold y
      rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h₀)]
    obtain ⟨f,hf,hf'⟩ := exists_dual_vector ℝ y (by rw [hu]; norm_num)
    refine ⟨(y,f),⟨hu,hf,by simpa [hu] using hf'⟩, fun p hp => ?_⟩
    have he : L y = 0 := L.ker.smul_mem _ hx
    exact congrFun he ⟨p,hp⟩
  obtain ⟨q,hq,hr⟩ := exists_seq_of_forall_finset_exists P r step
  exact ⟨fun i => (q i).1,fun i => (q i).2,fun i => (hq i).1,
    fun i => (hq i).2.1,fun i => (hq i).2.2,hr⟩

namespace Triangular

def weight (i : ℕ) : ℝ := (1/2 : ℝ)^(i*(i+1))

def slot (i : ℕ) := i*(i+2)

lemma slot_mono : StrictMono slot := by
  intro i j h
  unfold slot
  nlinarith

lemma weight_le (i : ℕ) : weight i ≤ (1/4)^i := by
  rw [show (1/4:ℝ) = (1/2)^2 by norm_num,← pow_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by cases i <;> nlinarith)

variable (p : Triangular Y) (x : NullSeq)

def term (i : ℕ) : Y := (weight i * x i) • p.v i

lemma term_norm (i : ℕ) : ‖p.term x i‖ = weight i * |x i| := by
  rw [term, norm_smul, p.unit, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (show 0 ≤ weight i by unfold weight; positivity)]

lemma term_le (i : ℕ) : ‖p.term x i‖ ≤ (1/4)^i * ‖x‖ := by
  rw [term_norm]
  exact mul_le_mul (weight_le i) (abs_eval_le x i) (abs_nonneg _) (by positivity)

variable [CompleteSpace Y]

lemma summable : Summable (p.term x) :=
  .of_norm_bounded ((summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/4 by norm_num)
    (by norm_num)).mul_right ‖x‖) (p.term_le x)

def H : NullSeq →ₗ[ℝ] Y where
  toFun x := ∑' i, p.term x i
  map_add' x y := by
    rw [← (p.summable x).tsum_add (p.summable y)]
    simp [term,mul_add,add_smul]
  map_smul' a x := by
    rw [RingHom.id_apply, ← (p.summable x).tsum_const_smul]
    simp [term,smul_smul,mul_left_comm]

lemma H_le : ‖p.H x‖ ≤ 4/3 * ‖x‖ := by
  have hs := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)).mul_right ‖x‖
  exact (tsum_of_norm_bounded hs (p.term_le x)).trans (by norm_num)

def rest (i : ℕ) : Y := ∑' n, p.term x (n+i)

lemma tail_sum (i : ℕ) : Summable (fun n => p.term x (n+i)) :=
  (summable_nat_add_iff i).mpr (p.summable x)

lemma head_le (i : ℕ) : ‖p.term x i‖ ≤ ‖p.rest x i‖ := by
  have he : p.φ i (p.rest x i) = weight i * x i := by
    rw [rest, (p.φ i).map_tsum (p.tail_sum x i), tsum_eq_single 0]
    · simp [term, p.diag]
    · intro n hn
      simp [term, p.kill i (n+i) (by omega)]
  have hb := (p.φ i).le_opNorm (p.rest x i)
  rw [he,p.norm,one_mul] at hb
  simpa [term,norm_smul,p.unit] using hb

lemma rest_le (i : ℕ) : ‖p.rest x i‖ ≤ 2^i * ‖p.H x‖ := by
  induction i with
  | zero => simp [rest,H]
  | succ i ih =>
    have he : p.rest x (i+1) = p.rest x i - p.term x i := by
      have hs := (p.tail_sum x i).tsum_eq_zero_add
      simp only [Nat.zero_add, show ∀ n, n+1+i = n+(i+1) by intros; omega] at hs
      unfold rest
      rw [hs,add_sub_cancel_left]
    rw [he,pow_succ]
    exact (norm_sub_le _ _).trans (by linarith [p.head_le x i])

lemma weighted_le : ‖W (sparse slot_mono x)‖ ≤ ‖p.H x‖ := by
  apply sup_le
  intro j
  rw [W_apply]
  by_cases he : ∃ i, slot i = j
  · obtain ⟨i,rfl⟩ := he
    rw [sparse_idx,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (1/2)^slot i by positivity)]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^i by positivity)
    rw [← mul_assoc,slot,show i*(i+2) = i+i*(i+1) by ring,pow_add,← mul_assoc,← mul_pow,
      show (2:ℝ)*(1/2) = 1 by norm_num,one_pow,one_mul]
    exact (p.term_norm x i).ge.trans ((p.head_le x i).trans (p.rest_le x i))
  · rw [sparse_off _ _ _ he,mul_zero,abs_zero]
    exact norm_nonneg _

lemma H_shift : ‖p.H (prepend 0 x)‖ ≤ ‖p.H x‖ / 2 := by
  change ‖∑' i, p.term (prepend 0 x) i‖ ≤ _
  rw [(p.summable _).tsum_eq_zero_add,show p.term (prepend 0 x) 0 = 0 by simp [term],zero_add]
  have hs := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_right
    (‖p.H x‖/4)
  refine (tsum_of_norm_bounded hs (fun i => ?_)).trans (by norm_num; linarith)
  have hi := abs_eval_le (W (sparse slot_mono x)) (slot i)
  rw [W_apply,sparse_idx,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (1/2)^slot i by positivity)] at hi
  rw [term_norm,prepend_succ,weight,show (i+1)*(i+1+1) = i+2+slot i by unfold slot; ring,
    pow_add,pow_add]
  linarith only [mul_le_mul_of_nonneg_left (hi.trans (p.weighted_le x))
    (show (0:ℝ) ≤ (1/2)^i by positivity)]

end Triangular

open Triangular

/-- A fixed first summand works against every infinite-dimensional Banach space.
The second factor need not have the FPP, a basis, or a given basic sequence. -/
theorem sum_fails [CompleteSpace Y] (h : ℕ → Test) (hy : ¬ FiniteDimensional ℝ Y) :
    ¬ FullFPP (WithLp 2 (X h × Y)) := by
  obtain ⟨p⟩ := triangular_exists hy
  let G : NullSeq →ₗ[ℝ] WithLp 2 (X h × Y) := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
    (((J h).comp (scatter slot_mono)).prod p.H)
  have normG (x) : ‖G x‖^2 = ‖J h (sparse slot_mono x)‖^2 + ‖p.H x‖^2 :=
    WithLp.prod_norm_sq_eq_of_L2 (G x)
  have lo (x) : ‖x‖^2 + ‖p.H x‖^2 ≤ ‖G x‖^2 := by
    rw [normG]
    exact add_le_add_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      ((sparse_norm slot_mono x).ge.trans (sparse_lower h _))) _
  have hi (x) : ‖G x‖^2 ≤ ‖x‖^2 + 27/25 * ‖p.H x‖^2 := by
    rw [normG]
    have hs := sparse_upper h (sparse slot_mono x)
    rw [sparse_norm] at hs
    linarith only [hs,(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (p.weighted_le x)]
  apply shift_obstruction G
  · intro x
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (lo x))
  · intro x
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    linarith only [hi x,sq_nonneg ‖x‖,(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (p.H_le x)]
  intro x hx
  have hp : 0 < ‖p.H x‖ := (W_pos (x := sparse slot_mono x) (by
    rw [← norm_pos_iff,sparse_norm]; exact norm_pos_iff.mpr hx)).trans_le (p.weighted_le x)
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hs := hi (prepend 0 x)
  rw [shift_norm] at hs
  linarith only [hs,lo x,sq_pos_of_pos hp,(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (p.H_shift x)]

end DirectTwo
