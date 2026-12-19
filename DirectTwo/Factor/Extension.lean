module

public import DirectTwo.Factor.Average

/-! Barroso §4: an extension compatible with changes of tail height. -/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace DirectTwo.Factor

variable {C : Set V} {R a b c : ℝ} {x y z : V} {h : ℕ → Test} {T F : V → V}

lemma Box.tri (hx : Box (x-y) a) (hy : Box (y-z) b) : Box (x-z) (a+b) := by
  rw [← sub_add_sub_cancel x y z]; exact hx.add hy

lemma Box.mul (hx : Box x a) (hy : Box y b) : Box (x*y) (a*b) := fun i => by
  rw [Pi.mul_apply, abs_mul]; exact mul_le_mul (hx i) (hy i) (abs_nonneg _) hx.nonneg

lemma Mask.shrink (hx : Mask x) (hy : Box y b) : Box (x*y) b := by
  have hb : Box x 1 := fun i => by rw [abs_of_nonneg (hx.unit i).1]; exact (hx.unit i).2
  simpa only [one_mul] using hb.mul hy

lemma Mask.diff (hx : Mask x) (hy : Box (y-z) b) : Box (x*y-x*z) b := by
  rw [← mul_sub]; exact hx.shrink hy

lemma Mask.other (hx : Mask x) (i : ℕ) : 0 ≤ 1 - x i ∧ 1 - x i ≤ 1 :=
  ⟨sub_nonneg.mpr (hx.unit i).2, sub_le_self _ (hx.unit i).1⟩

lemma Null.cut (hx : Null x) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : V in U, Box (x-m*x) ε := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hx.small hε)
  filter_upwards [full k,masks] with m he hm i
  by_cases hi : i < k
  · simp [he i hi,hε.le]
  rw [Pi.sub_apply, Pi.mul_apply, ← one_sub_mul, abs_mul, abs_of_nonneg (hm.other i).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hm.other i).2).trans (hk i (le_of_not_gt hi))

lemma Bound.level {L : Layer} (hx : Bound L x a) : ∃ r, Box x r ∧ Level L x r a := by
  refine ⟨⨆ i, |x i|, fun i => le_ciSup ⟨a,forall_mem_range.mpr hx.1⟩ i, ciSup_le hx.1, ?_⟩
  intro j
  rw [← le_sub_iff_add_le, Real.mul_iSup_of_nonneg (L.s_pos j).le]
  exact ciSup_le fun i => le_sub_iff_add_le.mpr (hx.2 j i)

lemma lift_lim (d : Domain C R) (hx : x ∈ closure C) : Tendsto (liftC d x) U (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun i => Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [full (i+1),lift_close d hx (half_pos hε)] with m hm he
  have hi := he i
  rw [Pi.sub_apply, Pi.mul_apply, hm i (by omega), one_mul] at hi
  rw [Real.dist_eq]; linarith

lemma lift_bound (d : Domain C R) (hx : x ∈ closure C) (hy : y ∈ closure C)
    (hb : Bound (outer h) (x-y) a) :
    LimitBound (outer h) U (fun m => liftC d x m - liftC d y m) a := by
  obtain ⟨r,hr,hl⟩ := hb.level
  refine level_limit ?_ ((lift_lim d hx).sub (lift_lim d hy)) hl
  intro ε hε
  filter_upwards [masks,lift_close d hx (half_pos hε),lift_close d hy (half_pos hε)] with m hm h₁ h₂
  exact ((h₁.tri (hm.diff hr)).tri h₂.symm).mono (by linarith)

def Along (d : Domain C R) (T F : V → V) :=
  ∀ x, Tendsto (fun m => T (liftC d x m)) U (𝓝 (F x))

lemma composition {d : Domain C R} (ht : Nonexp (outer h) C T) (hf : Along d T F)
    (hx : x ∈ closure C) {Y : V → V} (hy : MapsTo Y univ (closure C))
    (hc : 0 < c) (hc' : c < 1)
    (he : ∀ ε > 0, ∀ᶠ m : V in U, Box (Y m - blend m 1 c * x) ε) :
    Tendsto (fun m => F (Y m)) U (𝓝 (F x)) := by
  refine tendsto_pi_nhds.mpr fun i => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ := (d.box hx).nonneg
  have hp : 0 < ε/8 := by positivity
  have hs : 0 < R+1 := by linarith
  have hnear := blend_near ((lift_close d hx hp).and
    (Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp (hf x) i) _ hp)) hc hc' (div_pos hp hs)
  filter_upwards [hnear,he _ hp,masks] with a ha ha' hma
  have bound : ∀ᶠ b in U, dist (T (liftC d (Y a) b) i) (F x i) ≤ 3*ε/4 := by
    filter_upwards [ha,lift_close d (hy (mem_univ a)) hp,masks,covers a hma] with b hb hb' hmb hab
    obtain ⟨m,⟨hm,hm'⟩,hm₀⟩ := hb
    have h₁ : Box (b * Y a - blend a b c * x) (ε/8) := by
      have hid : b * (blend a 1 c * x) = blend a b c * x := by
        funext k
        simp only [blend,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply]
        rcases hab k with e|e <;> rw [e] <;> ring
      rw [← hid]; exact hmb.diff ha'
    have h₂ : Box (blend a b c * x - m*x) (ε/8) := by
      rw [← sub_mul]
      exact (hm₀.mul ((d.box hx).mono (show R ≤ R+1 by linarith))).mono
        (by rw [div_mul_cancel₀ _ hs.ne'])
    have h₃ := (((hb'.tri h₁).tri h₂).tri hm.symm).outer h
    have out := (ht (lift_mem d _ _) (lift_mem d _ _) h₃).1 i
    simp only [Pi.sub_apply] at out
    rw [Real.dist_eq] at hm' ⊢
    apply (abs_sub_le _ (T (liftC d x m) i) _).trans
    linarith only [out,hm',hε]
  exact lt_of_le_of_lt (le_of_tendsto ((tendsto_pi_nhds.mp (hf (Y a)) i).dist
    tendsto_const_nhds) bound) (by linarith)

structure Extension (d : Domain C R) (h : ℕ → Test) (F : V → V) : Prop where
  maps : MapsTo F (closure C) (closure C)
  inner : MapsTo F C C
  nonexp : Nonexp (outer h) (closure C) F
  comp : ∀ {x : V}, x ∈ closure C → ∀ {Y : V → V}, MapsTo Y univ (closure C) →
    ∀ {c : ℝ}, 0 < c → c < 1 → (∀ ε > 0, ∀ᶠ m : V in U, Box (Y m - blend m 1 c * x) ε) →
      Tendsto (fun m => F (Y m)) U (𝓝 (F x))

lemma lift_null (d : Domain C R) (hx : x ∈ closure C) (hn : Null x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in U, Box (liftC d x m - x) ε := by
  filter_upwards [lift_close d hx (half_pos hε),hn.cut (half_pos hε)] with m hm h₁
  exact (hm.tri h₁.symm).mono (by linarith)

lemma Domain.contains (d : Domain C R) (hx : x ∈ closure C) (hn : Null x) : x ∈ C := by
  apply d.closed _ hn
  intro ε hε
  obtain ⟨m,hm⟩ := (lift_null d hx hn hε).exists
  exact ⟨_,lift_mem d x m,hm⟩

theorem extend (d : Domain C R) (tm : MapsTo T C C) (ht : Nonexp (outer h) C T) :
    ∃ F, Extension d h F ∧ ∀ x ∈ C, F x = T x := by
  have hex (x : V) : ∃ z ∈ closure C, Tendsto (fun m => T (liftC d x m)) U (𝓝 z) := by
    apply d.compact.ultrafilter_le_nhds' (U.map fun m => T (liftC d x m))
    exact (show ∀ᶠ m in U, T (liftC d x m) ∈ closure C from
      Eventually.of_forall fun m => subset_closure (tm (lift_mem d x m)))
  choose F hm hf using hex
  have hi : ∀ x ∈ C, F x = T x := by
    intro x hx
    refine tendsto_nhds_unique (hf x) (tendsto_pi_nhds.mpr fun i =>
      Metric.tendsto_nhds.mpr fun ε hε => ?_)
    filter_upwards [lift_null d (subset_closure hx) (d.null _ hx) (half_pos hε)] with m he
    have hb := (ht (lift_mem d x m) hx (he.outer h)).1 i
    rw [Pi.sub_apply] at hb
    rw [Real.dist_eq]; linarith
  refine ⟨F, ⟨fun x _ => hm x, fun x hx => by rw [hi x hx]; exact tm hx, ?_,
    fun {_} hx {_} hy {_} hc hc' he => composition ht (show Along d T F from hf) hx hy hc hc' he⟩,hi⟩
  intro x hx y hy a ha
  apply LimitBound.bound _ ((hf x).sub (hf y))
  intro ε hε
  filter_upwards [lift_bound d hx hy ha ε hε] with m he
  exact ht (lift_mem d x m) (lift_mem d y m) he

end DirectTwo.Factor
