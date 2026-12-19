module

public import DirectTwo.Factor.Tail

/-! The two comparisons of Barroso §§5-6. The triangle inequality between
z and F(liftC z m) replaces the choice of a shared moving coordinate. -/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace DirectTwo.Factor

def Cone (C : Set V) (z : V) (a : ℝ) : Set V :=
  {x | ∃ ρ ∈ Icc a 1, ∃ u ∈ C, x = ρ • z + (1-ρ) • u}

def Cap (C : Set V) (z : V) (r : ℝ) := Cone C z (1-1/512) ∩ {x | Box (x-z) (r/256)}

def Link (h : ℕ → Test) (L : Layer) := ∀ (x : V) (a : ℝ),
  Bound L x a ↔ ∀ j, |(h j).eval x| ≤ a

variable {C : Set V} {R a b t s r : ℝ} {x y z : V} {Y Z F : V → V}
  {h : ℕ → Test} {L : Layer} {d : Domain C R}

lemma Link.rich (hl : Link h L) : Rich h := fun x b he => ((hl x b).mpr he).1

lemma Link.double (hl : Link h L) (hx : Box x a) : Bound L x (2*a) :=
  (hl _ _).mpr fun j => (h j).bound _ hx.nonneg fun i _ => hx i

lemma combine (hc : Convex ℝ C) (hx : x ∈ C) (hy : y ∈ C) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ w ∈ C, a • x + b • y = (a+b) • w := by
  rcases (add_nonneg ha hb).eq_or_lt with he|he
  · have h₀ : a = 0 := by linarith
    have h₁ : b = 0 := by linarith
    exact ⟨x, hx, by simp [h₀,h₁]⟩
  refine ⟨_, hc hx hy (div_nonneg ha he.le) (div_nonneg hb he.le)
    (by rw [← add_div, div_self he.ne']), ?_⟩
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ he.ne', mul_div_cancel₀ _ he.ne']

lemma cone_convex (hc : Convex ℝ C) : Convex ℝ (Cone C z a) := by
  rintro _ ⟨ρ,⟨hρ,hρ'⟩,x,hx,rfl⟩ _ ⟨σ,⟨hσ,hσ'⟩,y,hy,rfl⟩ b c hb hc' he
  obtain ⟨w,hw,hw'⟩ := combine hc hx hy (mul_nonneg hb (sub_nonneg.mpr hρ'))
    (mul_nonneg hc' (sub_nonneg.mpr hσ'))
  refine ⟨b*ρ+c*σ, ⟨by nlinarith, by nlinarith⟩, w, hw, ?_⟩
  rw [show 1-(b*ρ+c*σ) = b*(1-ρ)+c*(1-σ) by linarith, ← hw']
  module

lemma cap_convex (hc : Convex ℝ C) : Convex ℝ (Cap C z r) := by
  apply (cone_convex hc).inter
  intro x hx y hy a b ha hb he
  change Box (a • x + b • y - z) _
  rw [show a • x + b • y - z = a • (x-z) + b • (y-z) by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]]
  exact ((Box.smul' hx ha).add (Box.smul' hy hb)).mono (by rw [← add_mul,he,one_mul])

lemma cone_mem (d : Domain C R) (hz : z ∈ closure C) (ha : 0 ≤ a) (hx : x ∈ Cone C z a) :
    x ∈ closure C := by
  obtain ⟨ρ,hρ,u,hu,rfl⟩ := hx
  exact d.cv.closure hz (subset_closure hu) (ha.trans hρ.1) (sub_nonneg.mpr hρ.2) (by ring)

structure Exterior (d : Domain C R) (h : ℕ → Test) (F : V → V) (z : V) (r : ℝ) : Prop where
  ext : Extension d h F
  mem : z ∈ closure C
  tail : Tail z r
  fixed : F z = z

lemma Exterior.slide (e : Exterior d h F z r) (hx : x ∈ Cone C z a) (ht : 0 < t) (hta : t < a) :
    ∃ Y : V → V, (∀ m, Y m ∈ Cone C z t) ∧ Matches z x t Y ∧
      Tendsto (fun m => F (Y m)) U (𝓝 (F x)) := by
  have hxm := cone_mem d e.mem (ht.trans hta).le hx
  obtain ⟨ρ,hρ,u,hu,he⟩ := hx
  have hn : Null (x-ρ • z) := by rw [he,add_sub_cancel_left]; exact (d.null _ hu).smul _
  have htρ := hta.trans_le hρ.1
  have hm (m) : changeTail d z x ρ t m ∈ Cone C z t := by
    obtain ⟨v,hv,hv'⟩ := combine d.cv (lift_mem d z m) hu (sub_nonneg.mpr htρ.le) (sub_nonneg.mpr hρ.2)
    refine ⟨t,⟨le_rfl,htρ.le.trans hρ.2⟩,v,hv,?_⟩
    unfold changeTail
    rw [he,show 1-t = ρ-t+(1-ρ) by ring, ← hv']
    module
  have hh := matches_change d e.mem hn ht htρ hρ.2
  exact ⟨_,hm,hh,hh.images e.ext hxm (fun m => cone_mem d e.mem ht.le (hm m)) hn ht htρ⟩

lemma Matches.outer (hm : Matches z x t Y) (hz : Tail z r) (hx : Box x (a/4))
    (ht : |t| ≤ 1) (ht' : |t| * r ≤ a) : LimitBound (outer h) U Y a := by
  have h₀ := hx.nonneg
  refine level_limit (hm.upper hz (hx.mono (by linarith)) ht ht') hm.lim (outer_level fun j => ?_)
  exact ((h j).bound _ h₀ (fun i _ => hx i)).trans (by linarith)

lemma Exterior.lift_bound (e : Exterior d h F z r) :
    LimitBound (outer h) U (fun m => z - liftC d z m) r :=
  ((matches_self z).sub (matches_lift d e.mem)).outer e.tail
    (fun i => by simp; linarith [e.tail.pos]) (by norm_num) (by simp)

lemma Exterior.gap (e : Exterior d h F z r) (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hx : Box (x-z) ((1-t)*r/4)) (hy : Box (y-z) (s*r/4))
    (hm : Matches z x t Y) (hn : Matches z y s Z)
    (hY : ∀ m, Y m ∈ Cone C z t) (hZ : ∀ m, Z m ∈ Cone C z s) :
    Lower U (fun m => F (Y m) - F (Z m)) ((t-s)*r) := by
  have hu := (hm.sub (matches_self z)).outer (h := h) e.tail hx
    (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht.2)]; linarith [ht.1])
    (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht.2)])
  have hv := (hn.sub (matches_lift d e.mem)).outer (h := h) e.tail hy
    (by simpa only [sub_zero,abs_of_nonneg hs.1] using hs.2) (by rw [sub_zero,abs_of_nonneg hs.1])
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  filter_upwards [hu _ hε', hv _ hε'] with m h₁ h₂ hh
  have h₃ := (e.ext.nonexp (cone_mem d e.mem ht.1 (hY m)) e.mem h₁).1.symm
  rw [e.fixed] at h₃
  have h₄ := (e.ext.nonexp (cone_mem d e.mem hs.1 (hZ m)) (subset_closure (lift_mem d z m)) h₂).1
  have h₅ := (h₃.tri hh).tri h₄
  have h₆ : Null (z - F (liftC d z m) - (1:ℝ) • z) := by
    simpa using (d.null _ (e.ext.inner (lift_mem d z m))).smul (-1)
  linarith only [e.tail.floor one_pos h₆ h₅, hε]

theorem Exterior.recover (e : Exterior d h F z r) (hl : Link h L)
    (hx : x ∈ Cone C z (2/3)) (hy : y ∈ Cone C z (2/3))
    (hx' : Box (x-z) (3*r/32)) (hy' : Box (y-z) (3*r/32))
    (hb : Bound L (x-y) a) (ha : a ≤ r/16) : Bound L (F x - F y) a := by
  let t := 1/2 + 2*a/r
  have hr := e.tail.pos
  have ht : t * r = r/2 + 2*a := by unfold t; rw [add_mul,div_mul_cancel₀ _ hr.ne']; ring
  have ht₁ : 1/2 ≤ t := le_of_mul_le_mul_right (by linarith [hb.1.nonneg]) hr
  have ht₂ : t ≤ 5/8 := le_of_mul_le_mul_right (by linarith) hr
  have he : (t-1/2)*r = 2*a := by linarith
  obtain ⟨Y,hY,hm,h₁⟩ := e.slide hx (show 0 < t by linarith) (by linarith)
  obtain ⟨Z,hZ,hn,h₂⟩ := e.slide hy (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  have hg := e.gap ⟨by linarith,by linarith⟩ ⟨by norm_num,by norm_num⟩
    (hx'.mono (by linarith)) (hy'.mono (by linarith)) hm hn hY hZ
  rw [he] at hg
  have hd := hm.sub hn
  have hu : Upper U (fun m => Y m - Z m) (2*a) := hd.upper e.tail
    (hb.1.mono (by linarith [hb.1.nonneg])) (by rw [abs_of_nonneg (sub_nonneg.mpr ht₁)]; linarith)
    (by rw [abs_of_nonneg (sub_nonneg.mpr ht₁),he])
  have hp := level_limit hu hd.lim (outer_level (h := h) fun j =>
    by rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact (hl _ _).mp hb j)
  have hf : LimitBound (outer h) U (fun m => F (Y m)-F (Z m)) (2*a) := by
    intro ε hε
    filter_upwards [hp _ hε] with m he
    exact e.ext.nonexp (cone_mem d e.mem (by linarith) (hY m))
      (cone_mem d e.mem (by norm_num) (hZ m)) he
  have out := limit_level hg (h₁.sub h₂) hf le_rfl
  exact (hl _ _).mpr fun j => (level_outer out j).trans (by linarith)

theorem Exterior.compare (e : Exterior d h F z r) (hl : Link h L)
    (hx : x ∈ Cap C z r) (hy : y ∈ Cap C z r) (hb : Level L (x-y) (r/64) b) :
    Level L (F x-F y) (r/64) b := by
  have hr := e.tail.pos
  obtain ⟨Y,hY,hm,h₁⟩ := e.slide hx.1 (show (0:ℝ) < 31/32 by norm_num) (by norm_num)
  obtain ⟨Z,hZ,hn,h₂⟩ := e.slide hy.1 (show (0:ℝ) < 61/64 by norm_num) (by norm_num)
  have hg := e.gap ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩
    (hx.2.mono (by linarith)) (hy.2.mono (by linarith)) hm hn hY hZ
  rw [show (31/32-61/64)*r = r/64 by ring] at hg
  have hxy : Box (x-y) (r/64) := (hx.2.tri hy.2.symm).mono (by linarith)
  have hu := (hm.sub hn).upper e.tail hxy (by norm_num) (by norm_num; linarith)
  have hv := (hm.sub (matches_self z)).upper e.tail (hx.2.mono (show r/256 ≤ r/32 by linarith))
    (by norm_num) (by norm_num; linarith)
  have hw := (hn.sub (matches_self z)).upper e.tail (hy.2.mono (show r/256 ≤ 3*r/64 by linarith))
    (by norm_num) (by norm_num; linarith)
  refine limit_level hg (h₁.sub h₂) ?_ hb.1
  intro ε hε
  have hp : 0 < r/64 := by positivity
  filter_upwards [hu _ hp,hv _ hp,hw _ hp,level_limit hu (hm.sub hn).lim hb ε hε] with m h₃ h₄ h₅ h₆
  have hsmall : Bound L (Y m-Z m) (min (b+ε) (r/16)) := by
    rcases min_choice (b+ε) (r/16) with he|he <;> rw [he]
    · exact h₆
    · exact (hl.double h₃).mono (by linarith)
  have sub {u : V} {t : ℝ} (ht : 2/3 ≤ t) (hu : u ∈ Cone C z t) : u ∈ Cone C z (2/3) := by
    obtain ⟨ρ,hρ,w,hw,he⟩ := hu
    exact ⟨ρ,⟨ht.trans hρ.1,hρ.2⟩,w,hw,he⟩
  exact (e.recover hl (sub (by norm_num) (hY m)) (sub (by norm_num) (hZ m))
    (h₄.mono (by linarith)) (h₅.mono (by linarith)) hsmall (min_le_right _ _)).mono (min_le_left _ _)

end DirectTwo.Factor
