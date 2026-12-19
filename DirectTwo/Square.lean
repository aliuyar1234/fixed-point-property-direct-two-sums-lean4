module

public import DirectTwo.Sparse

/-! The same renorming may be used in both summands. -/

@[expose] public section
noncomputable section
namespace DirectTwo

variable (h : ℕ → Test)

def A : NullSeq →ₗ[ℝ] WithLp 2 (X h × X h) :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp ((J h).prod ((J h).comp W))

lemma graph_norm (x : NullSeq) : ‖A h x‖^2 = ‖J h x‖^2 + ‖J h (W x)‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 (A h x)

lemma graph_lower (x : NullSeq) : ‖x‖^2 + ‖W x‖^2 ≤ ‖A h x‖^2 := by
  rw [graph_norm]
  exact add_le_add ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (sparse_lower h x))
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (sparse_lower h (W x)))

lemma graph_upper (x : NullSeq) : ‖A h x‖^2 ≤ ‖x‖^2 + 29/25 * ‖W x‖^2 := by
  rw [graph_norm]
  linarith only [sparse_upper h x, sparse_upper h (W x),
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (W_le (W x))]

lemma graph_shift (x : NullSeq) (hx : x ≠ 0) : ‖A h (prepend 0 x)‖ < ‖A h x‖ := by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hi := graph_upper h (prepend 0 x)
  rw [shift_norm, W_shift] at hi
  linarith only [hi, graph_lower h x, sq_pos_of_pos (W_pos hx)]

/-- No hypothesis about the FPP of an individual summand is needed here. -/
theorem square_fails : ¬ FullFPP (WithLp 2 (X h × X h)) := by
  refine shift_obstruction (A h) ?_ ?_ (graph_shift h)
  · intro x
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (graph_lower h x))
  · intro x
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    linarith only [graph_upper h x, sq_nonneg ‖x‖,
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (W_le x)]

end DirectTwo
