module

public import DirectTwo.Renorm

/-! A sparse copy of c₀ on which the squared distortion is controlled by W. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace DirectTwo

def W : NullSeq →ₗ[ℝ] NullSeq where
  toFun x := {
    toFun := fun i => (1/2 : ℝ)^i * x i
    continuous_toFun := continuous_of_discreteTopology
    zero_at_infty' := by
      rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul (null_limit x) }
  map_add' x y := by ext i; exact mul_add _ _ _
  map_smul' a x := by ext i; exact mul_left_comm _ _ _

lemma W_apply (x : NullSeq) (i : ℕ) : W x i = (1/2 : ℝ)^i * x i := rfl

lemma W_le (x : NullSeq) : ‖W x‖ ≤ ‖x‖ := by
  apply sup_le
  intro i
  rw [W_apply, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2)^i)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans
    (abs_eval_le x i)

lemma W_pos {x : NullSeq} (hx : x ≠ 0) : 0 < ‖W x‖ := by
  apply norm_pos_iff.mpr
  intro he
  apply hx
  ext i
  have hi : W x i = 0 := by rw [he]; rfl
  rw [W_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left (by positivity)

lemma W_shift (x : NullSeq) : ‖W (prepend 0 x)‖ = ‖W x‖ / 2 := by
  have hw : W (prepend 0 x) = (1/2 : ℝ) • prepend 0 (W x) := by
    ext i
    cases i <;> simp [W_apply, pow_succ]
    ring
  rw [hw, norm_smul, shift_norm, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  ring

lemma eval_le_weight (x : NullSeq) (i : ℕ) : |x i| ≤ 2^i * ‖W x‖ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (abs_eval_le (W x) i) (by positivity : (0:ℝ) ≤ 2^i))
  rw [W_apply, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (1/2)^i), ← mul_assoc,
    ← mul_pow, show (2:ℝ) * (1/2) = 1 by norm_num, one_pow, one_mul]

variable (h : ℕ → Test)

/-- Surpass the support of each of the first 2i tests at coordinate i. -/
def idx (i : ℕ) : ℕ :=
  i + (Finset.range (2*i)).sup (fun j => (h j).supp.sup id) + 1

lemma idx_mono : StrictMono (idx h) := by
  intro i k hik
  exact Nat.add_lt_add_right (Nat.add_lt_add_of_lt_of_le hik
    (Finset.sup_mono (Finset.range_mono (by omega)))) _

lemma sees {i j : ℕ} (hij : idx h i ∈ (h j).supp) : 2*i ≤ j := by
  by_contra! hj
  have h₁ : idx h i ≤ (h j).supp.sup id := Finset.le_sup (f := id) hij
  have h₂ := Finset.le_sup (f := fun k => (h k).supp.sup id) (Finset.mem_range.mpr hj)
  unfold idx at h₁
  omega

section Scatter
variable {f : ℕ → ℕ} (hf : StrictMono f)

def sparse (x : NullSeq) : NullSeq where
  toFun := Function.extend f x 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite]
    intro s hs
    have ht := zero_at_infty x
    rw [cocompact_eq_cofinite] at ht
    apply mem_cofinite.mpr
    apply ((mem_cofinite.mp (ht hs)).image f).subset
    intro k hk
    change Function.extend f x 0 k ∉ s at hk
    by_cases he : ∃ i, f i = k
    · obtain ⟨i, rfl⟩ := he
      rw [hf.injective.extend_apply] at hk
      exact ⟨i, hk, rfl⟩
    · rw [Function.extend_apply' _ _ _ he] at hk
      exact (hk (mem_of_mem_nhds hs)).elim

@[simp] lemma sparse_idx (x : NullSeq) (i : ℕ) : sparse hf x (f i) = x i :=
  hf.injective.extend_apply _ _ _

lemma sparse_off (x : NullSeq) (k : ℕ) (he : ¬∃ i, f i = k) : sparse hf x k = 0 :=
  Function.extend_apply' _ _ _ he

def scatter : NullSeq →ₗ[ℝ] NullSeq where
  toFun := sparse hf
  map_add' x y := by
    ext k
    by_cases he : ∃ i, f i = k
    · obtain ⟨i, rfl⟩ := he; simp
    · simp [sparse_off hf _ k he]
  map_smul' a x := by
    ext k
    by_cases he : ∃ i, f i = k
    · obtain ⟨i, rfl⟩ := he; simp
    · simp [sparse_off hf _ k he]

lemma sparse_norm (x : NullSeq) : ‖sparse hf x‖ = ‖x‖ := by
  apply le_antisymm <;> apply sup_le
  · intro k
    by_cases he : ∃ i, f i = k
    · obtain ⟨i, rfl⟩ := he; rw [sparse_idx]; exact abs_eval_le x i
    · rw [sparse_off hf _ k he, abs_zero]; exact norm_nonneg _
  · intro i
    simpa only [sparse_idx] using abs_eval_le (sparse hf x) (f i)

end Scatter

def J : NullSeq →ₗ[ℝ] X h := (embed h).comp (scatter (idx_mono h))

lemma sparse_test (x : NullSeq) (j : ℕ) :
    |(h j).eval (sparse (idx_mono h) x)|^2 ≤ 4 * 2^j * ‖W x‖^2 := by
  have h0 : (0:ℝ) ≤ 2^j * ‖W x‖^2 := by positivity
  have ha : |(h j).eval (sparse (idx_mono h) x)| ≤ 2 * √(2^j * ‖W x‖^2) := by
    apply (h j).bound _ (Real.sqrt_nonneg _)
    intro k hk
    by_cases he : ∃ i, idx h i = k
    · obtain ⟨i, rfl⟩ := he
      rw [sparse_idx]
      refine (eval_le_weight x i).trans (Real.le_sqrt_of_sq_le ?_)
      rw [mul_pow, ← pow_mul, Nat.mul_comm i]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (sees h hk)) (sq_nonneg _)
    · rw [sparse_off _ _ k he, abs_zero]; exact Real.sqrt_nonneg _
  apply le_trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr ha)
  rw [mul_pow, Real.sq_sqrt h0]
  exact le_of_eq (by ring)

lemma square_estimate (a u : ℝ) (j : ℕ) :
    ((1 - β j/2)*a + β j*u)^2 ≤ a^2 + 2*β j*u^2 := by
  have hb := (β_pos j).le
  have hc : 0 ≤ 1 - β j/2 := by linarith [β_le j]
  linarith only [mul_nonneg (mul_nonneg hb hc) (sq_nonneg (a-2*u)), mul_nonneg hb (sq_nonneg a)]

theorem sparse_lower (x : NullSeq) : ‖x‖ ≤ ‖J h x‖ :=
  (sparse_norm (idx_mono h) x).ge.trans (le_gauge h _)

theorem sparse_upper (x : NullSeq) : ‖J h x‖^2 ≤ ‖x‖^2 + 2/25 * ‖W x‖^2 := by
  refine (Real.sq_le (by positivity)).mpr
    ⟨(neg_nonpos.mpr (Real.sqrt_nonneg _)).trans (norm_nonneg _), ?_⟩
  change gauge h (sparse (idx_mono h) x) ≤ _
  apply ciSup_le
  intro j
  apply Real.le_sqrt_of_sq_le
  unfold testNorm
  rw [sparse_norm]
  apply le_trans (square_estimate _ _ j)
  have hb := mul_le_mul_of_nonneg_left (sparse_test h x j) (β_pos j).le
  linarith only [hb, congrArg (fun z => z * ‖W x‖^2) (β_scale j)]

end DirectTwo
