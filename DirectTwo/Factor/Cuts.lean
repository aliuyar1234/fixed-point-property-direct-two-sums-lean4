module

public import DirectTwo.Factor.Balls
public import Mathlib.Data.Finset.Sort

/-! An ordered-cut version of the averaging filter in Barroso §4.
For every finite descending list of thresholds we prescribe the iterated
ultrafilter law of their cut positions. Unused thresholds can be inserted.
This lets us compare a concatenation with a single mask without interchanging limits. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace DirectTwo.Factor

structure Mask (m : V) : Prop where
  unit : ∀ i, m i ∈ Set.Icc (0:ℝ) 1
  fin : ∀ᶠ i in atTop, m i = 0

def Fit (r : ℝ) (k : ℕ) (m : V) := ∀ i, r ≤ m i ↔ i < k

def Levels (l : List ℝ) : Prop :=
  l.Pairwise (· > ·) ∧ ∀ r ∈ l, r ∈ Set.Ioc (0:ℝ) 1

def Good : List ℝ → (V → Prop) → Prop
  | [], P => ∀ m, Mask m → P m
  | r :: l, P => ∀ᶠ k in hyperfilter ℕ, Good l (fun m => Fit r k m → P m)

variable {l l' : List ℝ} {P Q : V → Prop} {r : ℝ}

lemma Levels.tail (h : Levels (r::l)) : Levels l :=
  ⟨(List.pairwise_cons.mp h.1).2, fun _ hr => h.2 _ (List.mem_cons_of_mem _ hr)⟩

lemma Levels.both (hl : Levels l) (hl' : Levels l') :
    ∃ t, Levels t ∧ l.Sublist t ∧ l'.Sublist t := by
  let s := l.toFinset ∪ l'.toFinset
  have ht := s.sortedGT_sort.pairwise
  refine ⟨_, ⟨ht, ?_⟩, List.sublist_of_subperm_of_pairwise (hl.1.nodup.subperm ?_) hl.1 ht,
    List.sublist_of_subperm_of_pairwise (hl'.1.nodup.subperm ?_) hl'.1 ht⟩
  · intro r hr
    simp [s] at hr
    exact hr.elim (hl.2 r) (hl'.2 r)
  · intro i hi; simp [s, hi]
  · intro i hi; simp [s, hi]

lemma Good.mono (hp : Good l P) (hpq : ∀ m, Mask m → P m → Q m) : Good l Q := by
  induction l generalizing P Q with
  | nil => exact fun m hm => hpq m hm (hp m hm)
  | cons r l ih =>
    rw [Good] at hp ⊢
    exact hp.mono fun _ hk => ih hk (fun m hm h f => hpq m hm (h f))

lemma Good.pad (hp : Good l P) (h : l.Sublist l') : Good l' P := by
  induction h generalizing P with
  | slnil => exact hp
  | cons r _ ih =>
    rw [Good]
    exact Eventually.of_forall fun _ => (ih hp).mono fun _ _ h _ => h
  | cons_cons r _ ih =>
    rw [Good] at hp ⊢
    exact hp.mono fun _ hk => ih hk

lemma Good.and (hp : Good l P) (hq : Good l Q) : Good l (fun m => P m ∧ Q m) := by
  induction l generalizing P Q with
  | nil => exact fun m hm => ⟨hp m hm, hq m hm⟩
  | cons r l ih =>
    rw [Good] at hp hq ⊢
    filter_upwards [hp,hq] with k hk hk'
    exact (ih hk hk').mono fun _ _ h f => ⟨h.1 f, h.2 f⟩

lemma Good.realize (hp : Good l P) (hl : Levels l) (m : V) (hm : Mask m) (k : ℕ)
    (h0 : ∀ i ≥ k, m i = 0) (cap : ℝ) (hc : 0 < cap)
    (ht : ∀ i < k, ∀ r ∈ l, r ≤ m i) (hh : ∀ r ∈ l, r < cap) :
    ∃ n, Mask n ∧ P n ∧ (∀ i < k, n i = m i) ∧ ∀ i ≥ k, n i < cap := by
  induction l generalizing P m k cap with
  | nil => exact ⟨m, hm, hp _ hm, fun _ _ => rfl, fun i hi => by rw [h0 i hi]; exact hc⟩
  | cons r l ih =>
    rw [Good] at hp
    obtain ⟨j, hj, hkj⟩ := (hp.and ((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop)).exists
    have hr := hl.2 r (by simp)
    have hlr := (List.pairwise_cons.mp hl.1).1
    let m' : V := fun i => if i < k then m i else if i < j then r else 0
    have h₀ (i) (hi : j ≤ i) : m' i = 0 := by simp [m', not_lt.mpr hi, not_lt.mpr (hkj.trans hi)]
    have hm' : Mask m' := by
      refine ⟨fun i => ?_, (eventually_ge_atTop j).mono h₀⟩
      unfold m'
      split
      · exact hm.unit i
      split
      · exact ⟨hr.1.le, hr.2⟩
      · simp
    have hab (i) (hi : i < j) : r ≤ m' i := by
      simp only [m', ite_eq_left hi]
      split
      · exact ht i ‹_› r (by simp)
      · exact le_rfl
    obtain ⟨n, hn, hP, he, hb⟩ := ih hj hl.tail m' hm' j h₀ r hr.1
      (fun i hi t ht => (hlr t ht).le.trans (hab i hi)) hlr
    have hf : Fit r j n := by
      intro i
      by_cases hi : i < j
      · rw [he i hi]; exact iff_of_true (hab i hi) hi
      · exact iff_of_false (not_le.mpr (hb i (le_of_not_gt hi))) hi
    refine ⟨n, hn, hP hf, fun i hi => ?_, fun i hi => ?_⟩
    · rw [he i (lt_of_lt_of_le hi hkj)]; simp [m',hi]
    · have hrc := hh r (by simp)
      by_cases hij : i < j
      · rw [he i hij]; simpa [m',not_lt.mpr hi,hij] using hrc
      · exact (hb i (le_of_not_gt hij)).trans hrc

def cuts : Filter V where
  sets := {s | ∃ l, Levels l ∧ Good l (· ∈ s)}
  univ_sets := ⟨[], by simp [Levels], fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨l,hl,h⟩ hst
    exact ⟨l,hl,h.mono fun _ _ hx => hst hx⟩
  inter_sets := by
    rintro s t ⟨l,hl,h⟩ ⟨l',hl',h'⟩
    obtain ⟨u,hu,hlu,hl'u⟩ := hl.both hl'
    exact ⟨u,hu,(h.pad hlu).and (h'.pad hl'u)⟩

instance : cuts.NeBot := by
  refine ⟨fun he => ?_⟩
  have hem : (∅ : Set V) ∈ cuts := by rw [he]; simp
  obtain ⟨l,hl,h⟩ := hem
  obtain ⟨_,_,hfalse,_⟩ := h.realize hl 0 ⟨by simp, by simp⟩ 0 (fun _ _ => rfl) 2
    (by norm_num) (by simp) (fun r hr => (hl.2 _ hr).2.trans_lt (by norm_num))
  exact hfalse

def U := Ultrafilter.of cuts

lemma Good.eventually (hp : Good l P) (hl : Levels l) : ∀ᶠ m in U, P m :=
  Ultrafilter.of_le cuts (show {m | P m} ∈ cuts from ⟨l,hl,hp⟩)

lemma masks : ∀ᶠ m in U, Mask m :=
  Good.eventually (l := []) (fun _ hm => hm) (by simp [Levels])

lemma full (k : ℕ) : ∀ᶠ m : V in U, ∀ i < k, m i = 1 := by
  refine Good.eventually (l := [1]) ?_ (by simp [Levels])
  rw [Good]
  filter_upwards [(eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop] with j hj
  exact fun m hm hf i hi => le_antisymm (hm.unit _).2 ((hf i).mpr (lt_of_lt_of_le hi hj))

lemma covers (a : V) (ha : Mask a) : ∀ᶠ b : V in U, ∀ i, a i = 0 ∨ b i = 1 := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp ha.fin
  exact (full k).mono fun b hb i => (lt_or_ge i k).elim (fun h => .inr (hb i h)) (fun h => .inl (hk i h))

/-- If no two admissible masks with the same threshold cuts can falsify P and Q
respectively, at least one assertion holds for the iterated law. -/
lemma split_good (l : List ℝ) (P Q : V → Prop)
    (hd : ∀ m n, Mask m → Mask n → (∀ r ∈ l, ∀ i, r ≤ m i ↔ r ≤ n i) → P m ∨ Q n) :
    Good l P ∨ Good l Q := by
  induction l generalizing P Q with
  | nil =>
    rw [Good, Good]
    by_cases hp : ∀ m, Mask m → P m
    · exact .inl hp
    push Not at hp
    obtain ⟨m,hm,hp⟩ := hp
    exact .inr fun n hn => (hd _ _ hm hn (by simp)).resolve_left hp
  | cons r l ih =>
    rw [Good, Good, ← Ultrafilter.eventually_or]
    refine Eventually.of_forall fun k => ih _ _ ?_
    intro m n hm hn hf
    by_cases h₁ : Fit r k m
    · by_cases h₂ : Fit r k n
      · have he := hd m n hm hn (by
          rintro s hs i
          rcases List.mem_cons.mp hs with rfl | hs
          · exact (h₁ i).trans (h₂ i).symm
          · exact hf _ hs i)
        exact he.imp (fun h _ => h) (fun h _ => h)
      · exact .inr fun h => False.elim (h₂ h)
    · exact .inl fun h => False.elim (h₁ h)

end DirectTwo.Factor
