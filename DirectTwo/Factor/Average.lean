module

public import DirectTwo.Factor.Blend
public import DirectTwo.Factor.Compact

/-! Lift each masked point of the coordinatewise closure back to the domain.
At each coordinate at most one cut costs more than the approximation tolerance. -/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace DirectTwo.Factor

def Null (x : V) := Tendsto x atTop (𝓝 0)

structure Domain (C : Set V) (R : ℝ) : Prop where
  ne : C.Nonempty
  cv : Convex ℝ C
  bd : ∀ x ∈ C, Box x R
  null : ∀ x ∈ C, Null x
  closed : ∀ x, Null x → (∀ ε > 0, ∃ y ∈ C, Box (y-x) ε) → x ∈ C

variable {C : Set V} {R : ℝ} {x y : V}

lemma Domain.box (d : Domain C R) (hx : x ∈ closure C) : Box x R :=
  closure_minimal (fun z hz => d.bd z hz) (box_closed R) hx

lemma Domain.compact (d : Domain C R) : IsCompact (closure C) := by
  apply (isCompact_univ_pi fun _ : ℕ => isCompact_Icc (a := -R) (b := R)).of_isClosed_subset
    isClosed_closure
  exact fun _ hx i _ => abs_le.mp (d.box hx i)

lemma Null.small (hx : Null x) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in atTop, |x i| ≤ ε := by
  filter_upwards [Metric.tendsto_nhds.mp hx ε hε] with i hi
  simpa [Real.dist_eq] using hi.le

lemma close_prefix (hx : x ∈ closure C) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ C, ∀ i < k, |z i - x i| ≤ ε := by
  have he : ∀ᶠ z : V in 𝓝 x, ∀ i ∈ Finset.range k, |z i - x i| ≤ ε := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    filter_upwards [Metric.tendsto_nhds.mp ((continuous_apply i).tendsto x) ε hε] with z hz
    simpa only [Real.dist_eq] using hz.le
  obtain ⟨z,hz,h⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually he).exists
  exact ⟨z,hz,fun _ hi => h _ (Finset.mem_range.mpr hi)⟩

lemma Domain.grid_step (d : Domain C R) (hx : x ∈ closure C)
    {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) (n k : ℕ) :
    Good (grid q n) fun m => (∀ i < k, (n:ℝ) ≤ m i * q) ∧
      ∃ y ∈ C, ∀ i, |n * y i - min (n:ℝ) (m i*q) * x i| ≤
        n*ε + if (n:ℝ) ≤ m i*q then 0 else 2*R := by
  induction n generalizing k with
  | zero =>
    intro m hm
    have he (i) := mul_nonneg (hm.unit i).1 hq.le
    exact ⟨fun _ _ => by simpa using he _, d.ne.some, d.ne.some_mem,
      fun i => by simp [he i]⟩
  | succ n ih =>
    rw [grid, Good]
    filter_upwards [(eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop] with j hj
    obtain ⟨z,hz,hz'⟩ := close_prefix hx j hε
    obtain ⟨b,hb⟩ := eventually_atTop.mp ((d.null z hz).small hε)
    apply (ih b).mono
    rintro m _ ⟨hb',y,hy,hy'⟩ hfit
    have hfit' (i : ℕ) : (n:ℝ)+1 ≤ m i*q ↔ i < j := (div_le_iff₀ hq).symm.trans (hfit i)
    have hpos : 0 < (n:ℝ)+1 := by positivity
    refine ⟨fun i hi => by rw [Nat.cast_succ]; exact (hfit' i).mpr (lt_of_lt_of_le hi hj),
      _, d.cv hy hz (by positivity : 0 ≤ (n:ℝ)/(n+1)) (by positivity : 0 ≤ (1:ℝ)/(n+1))
        (by rw [← add_div, div_self hpos.ne']), fun i => ?_⟩
    simp only [Nat.cast_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show ((n:ℝ)+1)*(n/(n+1)*y i + 1/(n+1)*z i) = n*y i + z i by field_simp]
    have hi := hy' i
    by_cases ha : (n:ℝ)+1 ≤ m i*q
    · have ha' : (n:ℝ) ≤ m i*q := by linarith
      rw [ite_eq_left ha', min_eq_left ha'] at hi
      rw [ite_eq_left ha, min_eq_left ha]
      rw [show (n:ℝ)*y i + z i - (n+1)*x i = (n*y i - n*x i) + (z i-x i) by ring]
      exact (abs_add_le _ _).trans (by linarith [hz' i ((hfit' i).mp ha)])
    rw [ite_eq_right ha, min_eq_right (le_of_not_ge ha)]
    by_cases ha' : (n:ℝ) ≤ m i*q
    · rw [ite_eq_left ha', min_eq_left ha'] at hi
      have htail : |(m i*q-n)*x i| ≤ R := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ha')]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (d.box hx i)
      rw [show (n:ℝ)*y i + z i - m i*q*x i = (n*y i - n*x i) + (z i - (m i*q-n)*x i) by ring]
      exact (abs_add_le _ _).trans (by linarith [d.bd z hz i, abs_sub (z i) ((m i*q-n)*x i)])
    · rw [ite_eq_right ha', min_eq_right (le_of_not_ge ha')] at hi
      rw [add_sub_right_comm]
      exact (abs_add_le _ _).trans (by linarith [hb i (le_of_not_gt fun h => ha' (hb' i h))])

lemma Domain.approx (d : Domain C R) (hx : x ∈ closure C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : V in U, ∃ y ∈ C, Box (y-m*x) ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2*R / (ε/2))
  have hn' := (div_lt_iff₀ (half_pos hε)).mp hn
  have hr := (d.box hx).nonneg
  have hp : 0 < (n:ℝ) := by nlinarith
  have h := (d.grid_step hx hp (half_pos hε) n 0).eventually (grid_levels hp le_rfl)
  filter_upwards [h,masks] with m hm hu
  obtain ⟨y,hy,hb⟩ := hm.2
  refine ⟨y,hy,fun i => ?_⟩
  have hi := hb i
  rw [min_eq_right (mul_le_of_le_one_left hp.le (hu.unit i).2)] at hi
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, Pi.sub_apply, Pi.mul_apply, mul_sub,
    ← mul_assoc, mul_comm (n:ℝ) (m i)]
  split at hi <;> linarith

lemma Domain.select (d : Domain C R) (z : V) : ∃ y ∈ C,
    Null z → ∀ ε > 0, (∃ u ∈ C, Box (u-z) ε) → Box (y-z) (2*ε) := by
  by_cases hz : Null z
  · by_cases h : ∀ ε > 0, ∃ u ∈ C, Box (u-z) ε
    · exact ⟨z, d.closed z hz h, fun _ ε hε _ i => by simp [hε.le]⟩
    push Not at h
    obtain ⟨δ,hδ,he⟩ := h
    let S := {a | ∃ u ∈ C, Box (u-z) a}
    by_cases hs : S.Nonempty
    · have hlo : δ ∈ lowerBounds S := by
        rintro a ⟨u,hu,hb⟩
        exact le_of_not_gt fun hl => he u hu (hb.mono hl.le)
      have hpos := hδ.trans_le (le_csInf hs hlo)
      obtain ⟨a,⟨u,hu,hb⟩,ha⟩ := exists_lt_of_csInf_lt hs (show sInf S < 2*sInf S by linarith)
      exact ⟨u,hu,fun _ ε _ hε => hb.mono (by linarith [csInf_le ⟨δ,hlo⟩ (show ε ∈ S from hε)])⟩
    · exact ⟨d.ne.some,d.ne.some_mem,fun _ _ _ hε => (hs ⟨_,hε⟩).elim⟩
  · exact ⟨d.ne.some,d.ne.some_mem,fun he => (hz he).elim⟩

def liftC (d : Domain C R) (x m : V) : V := (d.select (m*x)).choose

lemma lift_mem (d : Domain C R) (x m : V) : liftC d x m ∈ C := (d.select (m*x)).choose_spec.1

lemma lift_close (d : Domain C R) (hx : x ∈ closure C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : V in U, Box (liftC d x m - m*x) ε := by
  filter_upwards [masks,d.approx hx (half_pos hε)] with m hm he
  have hn : Null (m*x) := by
    exact tendsto_const_nhds.congr' (hm.fin.mono fun i hi => by simp [hi])
  simpa only [liftC, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
    (d.select (m*x)).choose_spec.2 hn _ (half_pos hε) he

end DirectTwo.Factor
