import DirectTwo

/-! Restate the counterexample independently of the project's definitions, with
the two-sum norm written out and an existential witness to failure. -/

theorem negative_answer :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E),
      (∀ C : Set E, C.Nonempty → IsClosed C → Bornology.IsBounded C → Convex ℝ C →
        ∀ T : C → C, (∀ x y, ‖(T x).val - (T y).val‖ ≤ ‖x.val - y.val‖) → ∃ x, T x = x) ∧
      (∃ D : Set (WithLp 2 (E × E)), D.Nonempty ∧ IsClosed D ∧ Bornology.IsBounded D ∧
        Convex ℝ D ∧ ∃ T : D → D,
          (∀ x y, √(‖(T x).val.fst - (T y).val.fst‖^2 + ‖(T x).val.snd - (T y).val.snd‖^2) ≤
            √(‖x.val.fst - y.val.fst‖^2 + ‖x.val.snd - y.val.snd‖^2)) ∧ ∀ x, T x ≠ x) := by
  obtain ⟨hp,hn⟩ := DirectTwo.counterexample
  refine ⟨DirectTwo.X DirectTwo.Factor.family, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro C he hc hb hv T ht
    exact hp C he hc hb hv T (fun x y => by
      rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]; exact ht x y)
  unfold DirectTwo.FullFPP at hn
  push Not at hn
  obtain ⟨D,he,hc,hb,hv,T,ht,hf⟩ := hn
  refine ⟨D,he,hc,hb,hv,T,fun x y => ?_,hf⟩
  have h := ht x y
  simp only [Subtype.dist_eq,WithLp.prod_dist_eq_of_L2] at h
  simpa only [dist_eq_norm] using h

#print axioms DirectTwo.Factor.factor_fpp
#print axioms DirectTwo.square_fails
#print axioms DirectTwo.counterexample
#print axioms DirectTwo.refutation
#print axioms DirectTwo.every_infinite_partner
#print axioms negative_answer
