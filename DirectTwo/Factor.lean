module

public import DirectTwo.Factor.Return

/-! Transfer the fixed point result on null sequences to the Banach space X. -/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace DirectTwo.Factor

def coord : X family →ₗ[ℝ] V where
  toFun x := (show NullSeq from x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma coord_inj : Function.Injective coord :=
  fun _ _ h => ZeroAtInftyContinuousMap.ext (congrFun h)

lemma coord_dist {x y : X family} {a : ℝ} :
    Bound (outer family) (coord x - coord y) a ↔ dist x y ≤ a := by
  rw [← map_sub,dist_eq_norm]
  exact outer_iff family (x-y)

lemma Null.realize {x : V} (hx : Null x) : ∃ u : X family, coord u = x := by
  let u : NullSeq := {
    toFun := x
    continuous_toFun := continuous_of_discreteTopology
    zero_at_infty' := by rw [cocompact_eq_cofinite,Nat.cofinite_eq_atTop]; exact hx }
  exact ⟨embed family u,rfl⟩

lemma coord_domain {C : Set (X family)} (hn : C.Nonempty) (hc : IsClosed C)
    (hb : Bornology.IsBounded C) (hv : Convex ℝ C) : ∃ R, Domain (coord '' C) R := by
  obtain ⟨R,hR⟩ := hb.exists_norm_le
  refine ⟨R,hn.image _,hv.linear_image _,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (box_norm x).mono ((le_gauge family x).trans (hR _ hx))
  · rintro _ ⟨x,_,rfl⟩
    exact null_limit x
  · intro x hx h
    obtain ⟨u,rfl⟩ := hx.realize
    refine ⟨u,?_,rfl⟩
    rw [← hc.closure_eq,Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := h _ (half_pos hε)
    exact ⟨y,hy,(coord_dist.mp (he.symm.outer family)).trans_lt (by linarith)⟩

/-- The instance of Barroso's theorem needed for the counterexample. -/
theorem factor_fpp : FullFPP (X family) := by
  intro C hn hc hb hv T ht
  obtain ⟨R,d⟩ := coord_domain hn hc hb hv
  let f (x : C) := coord x.val
  have hf : Function.Injective f := coord_inj.comp Subtype.val_injective
  let G := Function.extend f (f ∘ T) id
  have he (x) (hx : x ∈ C) : G (coord x) = coord (T ⟨x,hx⟩).val :=
    hf.extend_apply _ _ ⟨x,hx⟩
  have hm : MapsTo G (coord '' C) (coord '' C) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,(T ⟨x,hx⟩).property,(he x hx).symm⟩
  have hg : Nonexp (outer family) (coord '' C) G := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a ha
    rw [he x hx,he y hy,coord_dist]
    exact (ht ⟨x,hx⟩ ⟨y,hy⟩).trans (coord_dist.mp ha)
  obtain ⟨_,⟨x,hx,rfl⟩,hfix⟩ := domain_fixed d hm hg
  exact ⟨⟨x,hx⟩,hf ((he x hx).symm.trans hfix)⟩

end DirectTwo.Factor
