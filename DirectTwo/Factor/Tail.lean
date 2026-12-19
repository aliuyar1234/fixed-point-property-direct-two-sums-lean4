module

public import DirectTwo.Factor.Extension

/-! Tails and changes of tail height (Barroso §5). -/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace DirectTwo.Factor

variable {C : Set V} {R a b c t s ρ r : ℝ} {x y z : V} {Y Z F : V → V}
  {h : ℕ → Test} {d : Domain C R}

lemma Null.sub (hx : Null x) (hy : Null y) : Null (x-y) := by
  simpa only [sub_zero] using! (show Tendsto x atTop (𝓝 0) from hx).sub hy

lemma Null.add (hx : Null x) (hy : Null y) : Null (x+y) := by
  simpa only [add_zero] using! (show Tendsto x atTop (𝓝 0) from hx).add hy

lemma Null.smul (hx : Null x) (c : ℝ) : Null (c • x) := by
  simpa only [mul_zero] using! (show Tendsto x atTop (𝓝 0) from hx).const_mul c

/-- For z outside c₀, r is the positive limsup of the absolute coordinates. -/
structure Tail (z : V) (r : ℝ) : Prop where
  pos : 0 < r
  high : ∀ ε > 0, ∀ᶠ i in atTop, |z i| ≤ r + ε
  low : ∀ b, (∀ᶠ i in atTop, |z i| ≤ b) → r ≤ b

lemma tail_of_nonnull (hb : Box z R) (hn : ¬Null z) : ∃ r, Tail z r := by
  let S := {b | ∀ᶠ i in atTop, |z i| ≤ b}
  have hne : S.Nonempty := ⟨R, Eventually.of_forall hb⟩
  have hlo : (0:ℝ) ∈ lowerBounds S := by
    intro b hb
    obtain ⟨i,hi⟩ := (show ∀ᶠ i in atTop, |z i| ≤ b from hb).exists
    exact (abs_nonneg _).trans hi
  have he (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, |z i| ≤ sInf S + ε := by
    obtain ⟨b, hb, hb'⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
    exact Eventually.mono hb fun _ hi => hi.trans hb'.le
  refine ⟨sInf S, ?_, he, fun _ hy => csInf_le ⟨_,hlo⟩ hy⟩
  by_contra! hh
  apply hn
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [he _ (half_pos hε)] with i hi
  rw [Real.dist_eq,sub_zero]; linarith

lemma Tail.floor (hz : Tail z r) (hc : 0 < c) (hy : Null (x-c • z)) (hx : Box x a) : c*r ≤ a := by
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [mul_comm, ← le_div_iff₀ hc]
  apply hz.low
  filter_upwards [hy.small hε] with i hi
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,abs_sub_comm] at hi
  rw [le_div_iff₀ hc,mul_comm,← abs_of_pos hc,← abs_mul]
  simpa only [sub_zero] using (abs_sub_le (c*z i) (x i) 0).trans (by simp; linarith [hx i] :
    |c*z i - x i| + |x i - 0| ≤ a + ε)

lemma Tail.move (hz : Tail z r) (hc : 0 < c) (hy : Null (x-c • z)) : Tail x (c*r) := by
  refine ⟨mul_pos hc hz.pos, ?_, ?_⟩
  · intro ε hε
    filter_upwards [hy.small (half_pos hε), hz.high _ (div_pos (half_pos hε) hc)] with i hi hi'
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hi
    have h : |c*z i| ≤ c*r+ε/2 := by
      rw [abs_mul, abs_of_pos hc]
      linarith only [mul_le_mul_of_nonneg_left hi' hc.le, mul_div_cancel₀ (ε/2) hc.ne']
    linarith [abs_sub_abs_le_abs_sub (x i) (c*z i)]
  · intro b hb
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [mul_comm, ← le_div_iff₀ hc]
    apply hz.low
    filter_upwards [hy.small hε,hb] with i hi hi'
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,abs_sub_comm] at hi
    rw [le_div_iff₀ hc,mul_comm,← abs_of_pos hc,← abs_mul]
    linarith [abs_sub_abs_le_abs_sub (c*z i) (x i)]

/-- Up to a uniform o(1), Y m agrees with x on the head and t z on the tail. -/
def Matches (z x : V) (t : ℝ) (Y : V → V) :=
  ∀ ε > 0, ∀ᶠ m : V in U, Box (Y m - (m*x + (1-m)*(t • z))) ε

lemma Matches.sub (hx : Matches z x t Y) (hy : Matches z y s Z) :
    Matches z (x-y) (t-s) (fun m => Y m - Z m) := by
  intro ε hε
  filter_upwards [hx _ (half_pos hε),hy _ (half_pos hε)] with m hm hn
  rw [sub_smul, mul_sub, mul_sub, ← add_sub_add_comm, sub_sub_sub_comm]
  exact (hm.sub hn).mono (by linarith)

lemma matches_self (z : V) : Matches z z 1 (fun _ => z) := by
  intro ε hε
  exact Eventually.of_forall fun m i => by simp [sub_mul,hε.le]

lemma matches_lift (d : Domain C R) (hz : z ∈ closure C) : Matches z z 0 (liftC d z) := by
  intro ε hε
  simpa only [zero_smul,mul_zero,add_zero] using lift_close d hz hε

lemma Matches.lim (hx : Matches z x t Y) : Tendsto Y U (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun i => Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hx _ (half_pos hε),full (i+1)] with m hm hf
  have hi := hm i
  simp [hf i (by omega)] at hi
  rw [Real.dist_eq]; linarith

lemma Matches.upper (hm : Matches z x t Y) (hz : Tail z r) (hx : Box x a)
    (ht : |t| ≤ 1) (ht' : |t| * r ≤ a) : Upper U Y a := by
  intro ε hε
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hz.high _ (half_pos hε))
  filter_upwards [hm _ (half_pos hε),masks,full k] with m he hu hf
  have h₁ : Box (m*x + (1-m)*(t • z)) (a+ε/2) := by
    intro i
    by_cases hi : i < k
    · simpa [hf i hi] using (hx.mono (show a ≤ a+ε/2 by linarith)) i
    have hzi : |t*z i| ≤ a+ε/2 := by
      rw [abs_mul]
      linarith only [mul_le_mul_of_nonneg_left (hk i (le_of_not_gt hi)) (abs_nonneg t),
        ht', mul_le_mul_of_nonneg_right ht hε.le]
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (hu.unit i).1,abs_mul (1-m i),abs_of_nonneg (hu.other i).1]
    linarith only [mul_le_mul_of_nonneg_left ((hx.mono (show a ≤ a+ε/2 by linarith)) i) (hu.unit i).1,
      mul_le_mul_of_nonneg_left hzi (hu.other i).1]
  simpa only [sub_add_cancel] using (he.add h₁).mono (show ε/2 + (a+ε/2) ≤ a+ε by linarith)

def changeTail (d : Domain C R) (z x : V) (ρ t : ℝ) (m : V) : V :=
  x - (ρ-t) • (z - liftC d z m)

lemma matches_change (d : Domain C R) (hz : z ∈ closure C) (hx : Null (x-ρ • z))
    (ht : 0 < t) (hρ : t < ρ) (hle : ρ ≤ 1) : Matches z x t (changeTail d z x ρ t) := by
  intro ε hε
  filter_upwards [lift_close d hz (half_pos hε),hx.cut (half_pos hε)] with m hm hn
  have hid : changeTail d z x ρ t m - (m*x + (1-m)*(t • z)) =
      (x-ρ • z - m*(x-ρ • z)) + (ρ-t) • (liftC d z m - m*z) := by
    funext i
    simp only [changeTail, Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.one_apply]
    ring
  rw [hid]
  exact (hn.add (hm.smul' (sub_nonneg.mpr hρ.le))).mono (by nlinarith)

lemma Matches.images (hm : Matches z x t Y) (hf : Extension d h F) (hx : x ∈ closure C)
    (hy : ∀ m, Y m ∈ closure C) (hn : Null (x-ρ • z)) (ht : 0 < t) (hρ : t < ρ) :
    Tendsto (fun m => F (Y m)) U (𝓝 (F x)) := by
  have hp := ht.trans hρ
  have h₁ := (div_lt_one hp).mpr hρ
  refine hf.comp hx (fun m _ => hy m) (div_pos ht hp) h₁ (fun ε hε => ?_)
  filter_upwards [hm _ (half_pos hε),hn.cut (half_pos hε)] with m he hm'
  have hid : m*x + (1-m)*(t • z) - blend m 1 (t/ρ) * x =
      -((t/ρ) • (x-ρ • z - m*(x-ρ • z))) := by
    funext i
    simp only [blend,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,
      Pi.mul_apply,Pi.one_apply]
    field_simp
    ring
  refine (he.tri (b := (t/ρ)*(ε/2)) ?_).mono (by nlinarith)
  rw [hid]; exact (hm'.smul' (div_pos ht hp).le).neg

end DirectTwo.Factor
