module

public import DirectTwo.Factor.Balls

/-! Normal structure and the minimal invariant set argument (Barroso §3).
Instead of a diametral net, use a strict radius on a neighborhood of each point
and average the centers of a finite subcover. -/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace DirectTwo.Factor

def Nonexp (L : Layer) (K : Set V) (F : V → V) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ∀ ⦃a⦄, Bound L (x-y) a → Bound L (F x - F y) a

def Rich (h : ℕ → Test) : Prop := ∀ (x : V) (a : ℝ), (∀ j, |(h j).eval x| ≤ a) → Box x a

variable {h : ℕ → Test} {K : Set V} {D : ℝ}

lemma outer_level {u : V} (ht : ∀ j, |(h j).eval u| ≤ D/2) : Level (outer h) u D D := by
  refine ⟨le_rfl, fun j => ?_⟩
  change (1-β j/2)*D + β j*|(h j).eval u| ≤ D
  linarith only [mul_le_mul_of_nonneg_left (ht j) (β_pos j).le]

lemma level_outer {u : V} (ht : Level (outer h) u D D) (j : ℕ) : |(h j).eval u| ≤ D/2 := by
  have he : (1-β j/2)*D + β j*|(h j).eval u| ≤ D := ht.2 j
  apply le_of_mul_le_mul_left _ (β_pos j)
  linarith

lemma local_center (hc : Convex ℝ K) (hD : 0 < D)
    (hd : ∀ x ∈ K, ∀ y ∈ K, Bound (outer h) (x-y) D) {w y : V} (hw : w ∈ K) (hy : y ∈ K)
    (j : ℕ) (hj : D/2 < |(h j).eval (w-y)|) :
    ∃ v ∈ K, ∃ a < D, ∀ᶠ x in 𝓝[K] w, Bound (outer h) (x-v) a := by
  obtain ⟨c, hc₁, hc₂⟩ := exists_between hj
  let d := (D - β j*c) / (1-β j/2)
  have hp : 0 < 1-β j/2 := (outer h).s_pos j
  have hdD : d < D := (div_lt_iff₀ hp).mpr (by linarith [mul_lt_mul_of_pos_left hc₁ (β_pos j)])
  have small {x} (hx : x ∈ K) (hx' : c ≤ |(h j).eval (x-y)|) : Box (x-y) d := by
    intro i
    apply (le_div_iff₀ hp).mpr
    have he : (1-β j/2)*|(x-y) i| + β j*|(h j).eval (x-y)| ≤ D := (hd x hx y hy).2 j i
    linarith only [he, mul_le_mul_of_nonneg_left hx' (β_pos j).le]
  have hd₀ := (small hw hc₂.le).nonneg
  let v := (7/8:ℝ) • w + (1/8:ℝ) • y
  let b := 7/8*D + 1/8*d
  have hb : b < D := by unfold b; linarith
  have ht : Tendsto (fun x : V => x) (𝓝[K] w) (𝓝 w) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hu : Upper (𝓝[K] w) (fun x => x-v) b := by
    intro ε hε
    have he := (((test_cont (h j)).tendsto _).comp (ht.sub (tendsto_const_nhds (x := y)))).abs
    filter_upwards [eventually_mem_nhdsWithin, he.eventually_const_lt hc₂] with x hx hx'
    rw [show x-v = (7/8:ℝ) • (x-w) + (1/8:ℝ) • (x-y) by unfold v; module]
    exact (((hd x hx w hw).1.smul' (by norm_num : (0:ℝ) ≤ 7/8)).add
      ((small hx hx'.le).smul' (by norm_num : (0:ℝ) ≤ 1/8))).mono (le_add_of_nonneg_right hε.le)
  have hl : Level (outer h) (w-v) b b := by
    apply outer_level
    intro k
    have h₁ : Box (w-v) (1/8*D) := by
      rw [show w-v = (1/8:ℝ) • (w-y) by unfold v; module]
      exact (hd w hw y hy).1.smul' (by norm_num)
    exact ((h k).bound _ h₁.nonneg (fun i _ => h₁ i)).trans (by unfold b; linarith)
  refine ⟨v, hc hw hy (by norm_num) (by norm_num) (by norm_num), b + (D-b)/2, by linarith, ?_⟩
  exact level_limit hu (ht.sub tendsto_const_nhds) hl _ (by linarith)

lemma normal (hr : Rich h) (hn : K.Nonempty) (hk : IsCompact K) (hc : Convex ℝ K)
    (hD : 0 < D) (hd : ∀ x ∈ K, ∀ y ∈ K, Bound (outer h) (x-y) D) :
    ∃ v ∈ K, ∃ a < D, ∀ x ∈ K, Bound (outer h) (x-v) a := by
  let P := fun s : Set V => ∃ v ∈ K, ∃ a < D, ∀ x ∈ s, x ∈ K → Bound (outer h) (x-v) a
  suffices P K by
    obtain ⟨v, hv, a, ha, he⟩ := this
    exact ⟨v, hv, a, ha, fun x hx => he x hx hx⟩
  refine hk.induction_on (p := P) ⟨hn.some, hn.some_mem, 0, hD, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨v,hv,a,ha,h⟩
    exact ⟨v,hv,a,ha, fun x hx => h x (hst hx)⟩
  · rintro s t ⟨v,hv,a,ha,hs⟩ ⟨w,hw,b,hb,ht⟩
    refine ⟨_, hc hv hw (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),
      (max a b + D)/2, by have := max_lt ha hb; linarith, fun x hx hx' => ?_⟩
    rw [show x - ((1/2:ℝ) • v + (1/2:ℝ) • w) = (1/2:ℝ) • (x-v) + (1/2:ℝ) • (x-w) by module]
    rcases hx with hx|hx
    · exact (((hs x hx hx').smul (by norm_num : (0:ℝ) ≤ 1/2)).add
        ((hd x hx' w hw).smul (by norm_num : (0:ℝ) ≤ 1/2))).mono (by linarith [le_max_left a b])
    · exact (((hd x hx' v hv).smul (by norm_num : (0:ℝ) ≤ 1/2)).add
        ((ht x hx hx').smul (by norm_num : (0:ℝ) ≤ 1/2))).mono (by linarith [le_max_right a b])
  · intro w hw
    by_cases hall : ∀ y ∈ K, ∀ j, |(h j).eval (w-y)| ≤ D/2
    · exact ⟨K, self_mem_nhdsWithin, w, hw, _, show 51/50*(D/2) < D by linarith,
        fun x hx _ => (hr _ _ (hall x hx)).symm.outer h⟩
    push Not at hall
    obtain ⟨y,hy,j,hj⟩ := hall
    obtain ⟨v,hv,a,ha,he⟩ := local_center hc hD hd hw hy j hj
    exact ⟨{x | Bound (outer h) (x-v) a}, he, v, hv, a, ha, fun _ hx _ => hx⟩

lemma bconvex (L : Layer) (a : ℝ) (y : V) : Convex ℝ {x | Bound L (x-y) a} := by
  intro x hx z hz c d hc hd he
  change Bound L (c • x + d • z - y) a
  rw [show c • x + d • z - y = c • (x-y) + d • (z-y) by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, he, one_smul]]
  exact ((Bound.smul hx hc).add (Bound.smul hz hd)).mono (by rw [← add_mul, he, one_mul])

lemma compact_fixed (hr : Rich h) (hn : K.Nonempty) (hk : IsCompact K) (hc : Convex ℝ K)
    {R : ℝ} (hb : ∀ x ∈ K, Box x R) {F : V → V} (hm : MapsTo F K K)
    (hf : Nonexp (outer h) K F) : ∃ z ∈ K, F z = z := by
  let S := {A : Set V | A.Nonempty ∧ IsCompact A ∧ Convex ℝ A ∧ MapsTo F A A}
  have hz : ∃ A ⊆ K, Minimal (· ∈ S) A := by
    refine zorn_superset_nonempty S ?_ K ⟨hn, hk, hc, hm⟩
    intro c hs ht hn'
    have : Nonempty c := hn'.to_subtype
    have : Std.Refl (flip fun s t : Set V => s ⊆ t) := ⟨fun _ => Subset.rfl⟩
    have hcomp : ∀ A ∈ c, IsCompact A := fun _ ha => (hs ha).2.1
    have hcl : ∀ A ∈ c, IsClosed A := fun _ ha => (hcomp _ ha).isClosed
    have hne := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      (S := c) ht.symm.directedOn (fun _ ha => (hs ha).1) hcomp hcl
    refine ⟨⋂₀ c, ⟨hne, (hcomp _ hn'.some_mem).of_isClosed_subset (isClosed_sInter hcl)
      (sInter_subset_of_mem hn'.some_mem), convex_sInter fun _ ha => (hs ha).2.2.1, ?_⟩,
      fun _ ha => sInter_subset_of_mem ha⟩
    exact fun _ hx A ha => (hs ha).2.2.2 (hx A ha)
  obtain ⟨A,hA,minA⟩ := hz
  obtain ⟨hnA,hkA,hcA,hmA⟩ := minA.1
  obtain ⟨z,hz⟩ := hnA
  let radii := {r | ∀ x ∈ A, ∀ y ∈ A, Bound (outer h) (x-y) r}
  have hrn : radii.Nonempty := ⟨_, fun x hx y hy => ((hb _ (hA hx)).sub (hb _ (hA hy))).outer h⟩
  have hrl : BddBelow radii := ⟨0, fun _ hy => (hy z hz z hz).1.nonneg⟩
  let D := sInf radii
  have hd : ∀ x ∈ A, ∀ y ∈ A, Bound (outer h) (x-y) D := by
    exact fun x hx y hy => ⟨fun i => le_csInf hrn fun _ ha => (ha x hx y hy).1 i,
      fun j i => le_csInf hrn fun _ ha => (ha x hx y hy).2 j i⟩
  by_cases hD : 0 < D
  · obtain ⟨v,hv,a,ha,hv'⟩ := normal hr ⟨z,hz⟩ hkA hcA hD hd
    let ball := fun y : V => {x | Bound (outer h) (x-y) a}
    have hcl (y : V) : IsClosed (ball y) :=
      (bound_closed (outer h) a).preimage (continuous_id.sub continuous_const)
    let G := A ∩ ⋂ y ∈ A, ball y
    have hG : G ∈ S := by
      refine ⟨⟨v,hv,mem_iInter₂.mpr fun y hy => (hv' y hy).symm⟩,
        hkA.inter_right (isClosed_biInter fun y _ => hcl y),
        hcA.inter (convex_iInter₂ fun y _ => bconvex _ _ y), ?_⟩
      intro u hu
      have sub : ∀ x ∈ A, F x ∈ A ∩ ball (F u) := fun x hx =>
        ⟨hmA hx, hf (hA hx) (hA hu.1) (Bound.symm (mem_iInter₂.mp hu.2 x hx))⟩
      have he : A ∩ ball (F u) = A := minA.eq_of_le
        ⟨⟨F z, sub z hz⟩, hkA.inter_right (hcl _), hcA.inter (bconvex _ _ _),
          fun x hx => sub x hx.1⟩ inter_subset_left
      exact ⟨hmA hu.1, mem_iInter₂.mpr fun y hy =>
        (show Bound (outer h) (y-F u) a from (show y ∈ A ∩ ball (F u) by rw [he]; exact hy).2).symm⟩
    have he : G = A := minA.eq_of_le hG inter_subset_left
    have har : a ∈ radii := fun x hx y hy =>
      mem_iInter₂.mp (show x ∈ G by rw [he]; exact hx).2 y hy
    exact (ha.not_ge (csInf_le hrl har)).elim
  · refine ⟨z,hA hz,?_⟩
    funext i
    have hi := (hd _ (hmA hz) z hz).1 i
    rw [Pi.sub_apply] at hi
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (hi.trans (le_of_not_gt hD)))

end DirectTwo.Factor
