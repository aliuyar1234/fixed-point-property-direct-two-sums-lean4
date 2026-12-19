module

public import DirectTwo.Factor.Rigidity

/-! Barroso, Lemma 7.2 and Proposition 5.1. An exterior fixed point forces
the extension to fix short chords towards the domain, hence their endpoints. -/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace DirectTwo.Factor

variable {C : Set V} {R r t : ℝ} {u z : V} {T F : V → V} {d : Domain C R}

lemma cap_step (hu : u ∈ C) (ht : 0 ≤ t) (ht' : t ≤ 1/512)
    (hb : Box (t • (u-z)) (r/256)) : blend z u t ∈ Cap C z r := by
  refine ⟨⟨1-t,⟨by linarith,by linarith⟩,u,hu,by simp [blend]⟩,?_⟩
  change Box (blend z u t - z) _
  rwa [show blend z u t - z = t • (u-z) by unfold blend; module]

theorem Exterior.step (e : Exterior d family F z r) (hu : u ∈ C)
    (ht : 0 < t) (ht' : t ≤ 1/512) (hb : Box (t • (u-z)) (r/256)) :
    F (blend z u t) = blend z u t := by
  have hr := e.tail.pos
  have hp : 0 < 1-t := by linarith
  let x := blend z u t
  have hx : x ∈ Cap C z r := cap_step hu ht.le ht' hb
  have hz : z ∈ Cap C z r := by
    simpa [blend] using cap_step (z := z) (r := r) hu le_rfl (by norm_num)
      (fun i => by simp; linarith)
  obtain ⟨μ,hμ,he⟩ := e.scalar hx hz
  rw [e.fixed] at he
  have hm := (abs_le.mp hμ).2
  have hc : 0 < 1-μ*t := by nlinarith
  have hl : (1-μ*t)*r ≤ (1-t)*r := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨m,ha⟩ := (e.lift_bound _ (lt_min hr hε)).exists
    let w := liftC d z m
    let y := blend z w t
    have hw : w ∈ C := lift_mem d _ _
    have hy : y ∈ Cap C z r := by
      apply cap_step hw ht.le ht'
      exact (ha.1.symm.smul' ht.le).mono (by nlinarith [min_le_left r ε])
    obtain ⟨ν,_,hf⟩ := e.scalar hy hx
    have hn : Null (F y - F w - (1-μ*t) • z) := by
      rw [show F y - F w - (1-μ*t) • z = (ν*t) • (w-u) + (μ*t) • u - F w by
        rw [sub_eq_iff_eq_add.mp hf,sub_eq_iff_eq_add.mp he]
        unfold y x blend; module]
      exact ((((d.null _ hw).sub (d.null _ hu)).smul _).add ((d.null _ hu).smul _)).sub
        (d.null _ (e.ext.inner hw))
    have hyw : Bound (outer family) (y-w) ((1-t)*(r+min r ε)) := by
      rw [show y-w = (1-t) • (z-w) by unfold y blend; module]
      exact ha.smul hp.le
    have hout := e.ext.nonexp (cone_mem d e.mem (by norm_num) hy.1) (subset_closure hw) hyw
    exact (e.tail.floor hc hn hout.1).trans (by nlinarith [min_le_right r ε, lt_min hr hε])
  have hμ' : μ = 1 := le_antisymm hm (le_of_mul_le_mul_right
    (by linarith [le_of_mul_le_mul_right hl hr]) ht)
  rw [hμ',one_smul] at he
  exact sub_left_inj.mp he

theorem Exterior.endpoint (e : Exterior d family F z r) (hu : u ∈ C) : F u = u := by
  have hr := e.tail.pos
  have hR := (d.bd u hu).nonneg
  have hR' : 0 < R+R+1 := by positivity
  let t := min (1/512) (r/256/(R+R+1))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/512 := min_le_left _ _
  have hp : 0 < 1-t := by linarith
  have he : t*(R+R) ≤ r/256 := by
    have hh : t*(R+R+1) ≤ r/256 := (le_div_iff₀ hR').mp (min_le_right _ _)
    linarith
  let w (n : ℕ) := u + (1-t)^n • (z-u)
  have hb (n : ℕ) : Box (w n-u) ((1-t)^n*(R+R)) := by
    unfold w
    rw [add_sub_cancel_left]
    exact ((d.box e.mem).sub (d.bd _ hu)).smul' (pow_nonneg hp.le n)
  have hw (n : ℕ) : Exterior d family F (w n) ((1-t)^n*r) := by
    induction n with
    | zero => simpa [w] using e
    | succ n ih =>
      have hstep : w (n+1) = blend (w n) u t := by unfold w blend; rw [pow_succ]; module
      refine ⟨e.ext,?_,e.tail.move (pow_pos hp _) ?_,?_⟩
      · rw [hstep]
        exact d.cv.closure ih.mem (subset_closure hu) hp.le ht.le (by ring)
      · rw [show w (n+1) - (1-t)^(n+1) • z = (1-(1-t)^(n+1)) • u by unfold w; module]
        exact (d.null _ hu).smul _
      · rw [hstep]
        apply ih.step hu ht ht'
        exact ((hb n).symm.smul' ht.le).mono (by
          linarith only [mul_le_mul_of_nonneg_left he (pow_nonneg hp.le n)])
  have hd (n : ℕ) : Box (F u-u) ((1-t)^n * ((51/50+1)*(R+R))) := by
    have hf := (e.ext.nonexp (subset_closure hu) (hw n).mem ((hb n).symm.outer family)).1
    rw [(hw n).fixed] at hf
    exact (hf.tri (hb n)).mono (by linarith)
  have hl : Tendsto (fun n : ℕ => (1-t)^n * ((51/50+1)*(R+R))) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le
      (by linarith)).mul_const ((51/50+1)*(R+R))
  funext i
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto hl (Eventually.of_forall fun n => hd n i)))

theorem domain_fixed (d : Domain C R) (tm : MapsTo T C C) (ht : Nonexp (outer family) C T) :
    ∃ u ∈ C, T u = u := by
  obtain ⟨F,hF,hi⟩ := extend d tm ht
  obtain ⟨z,hz,hf⟩ := compact_fixed family_link.rich d.ne.closure d.compact d.cv.closure
    (fun _ => d.box) hF.maps hF.nonexp
  by_cases hn : Null z
  · have hm := d.contains hz hn
    exact ⟨z,hm,(hi z hm).symm.trans hf⟩
  obtain ⟨r,hr⟩ := tail_of_nonnull (d.box hz) hn
  have e : Exterior d family F z r := ⟨hF,hz,hr,hf⟩
  obtain ⟨u,hu⟩ := d.ne
  exact ⟨u,hu,(hi u hu).symm.trans (e.endpoint hu)⟩

end DirectTwo.Factor
