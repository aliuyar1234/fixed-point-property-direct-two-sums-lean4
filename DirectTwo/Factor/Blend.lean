module

public import DirectTwo.Factor.Cuts

/-! The composition law. A threshold above c reads only the first mask;
a threshold at or below c reads only the second one. The order is essential. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace DirectTwo.Factor

variable {l : List ℝ} {P : V → Prop} {a b : V} {r c : ℝ}

def blend (a b : V) (c : ℝ) : V := (1-c) • a + c • b

lemma high_fit (hb : Mask b) (hab : ∀ i, a i = 0 ∨ b i = 1)
    (hc : 0 < c) (hc' : c < 1) (hr : c < r) (k : ℕ) (hf : Fit ((r-c)/(1-c)) k a) :
    Fit r k (blend a b c) := by
  intro i
  rw [← hf i, div_le_iff₀ (sub_pos.mpr hc')]
  simp only [blend,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases hab i with he|he
  · rw [he]; constructor <;> intro h <;> nlinarith [(hb.unit i).2]
  · rw [he]; constructor <;> intro h <;> linarith

lemma low_scaled (hp : Good l P) (ha : Mask a) (hc : 0 < c) (hc' : c < 1)
    (hl : Levels l) (hr : ∀ r ∈ l, r ≤ c) :
    Good (l.map (· / c)) (fun b => (∀ i, a i = 0 ∨ b i = 1) → P (blend a b c)) := by
  induction l generalizing P with
  | nil =>
    intro b hb _
    apply hp
    constructor
    · intro i
      simp only [blend,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Set.mem_Icc]
      constructor <;> nlinarith [(ha.unit i).1,(ha.unit i).2,(hb.unit i).1,(hb.unit i).2]
    · filter_upwards [ha.fin,hb.fin] with i hi hi'
      simp [blend,hi,hi']
  | cons r l ih =>
    rw [Good] at hp
    rw [List.map_cons, Good]
    filter_upwards [hp] with k hk
    apply (ih hk hl.tail fun t ht => hr t (List.mem_cons_of_mem _ ht)).mono
    intro b _ h hf hab
    apply h hab
    intro i
    rw [← hf i, div_le_iff₀ hc]
    simp only [blend,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases hab i with he|he
    · rw [he]; constructor <;> intro h <;> linarith
    · have hrc := hr r (by simp)
      rw [he]; constructor <;> intro h <;> nlinarith [(ha.unit i).1]

def high (l : List ℝ) (c : ℝ) := (l.filter (fun r => decide (c < r))).map (fun r => (r-c)/(1-c))

lemma high_scaled (hp : Good l P) (hl : Levels l) (hc : 0 < c) (hc' : c < 1) :
    Good (high l c) (fun a => ∀ᶠ b in U, P (blend a b c)) := by
  induction l generalizing P with
  | nil =>
    intro a ha
    have he := (low_scaled hp ha hc hc' hl (by simp)).eventually (by simp [Levels])
    exact (he.and (covers a ha)).mono fun _ h => h.1 h.2
  | cons r l ih =>
    by_cases hr : c < r
    · have he : high (r::l) c = (r-c)/(1-c) :: high l c := by simp [high,hr]
      rw [he, Good]
      rw [Good] at hp
      filter_upwards [hp] with k hk
      apply (ih hk hl.tail).mono
      intro a ha h hf
      filter_upwards [h,masks,covers a ha] with b hb hb' hab
      exact hb (high_fit hb' hab hc hc' hr k hf)
    · have hle : ∀ t ∈ r::l, t ≤ c := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact le_of_not_gt hr
        · exact ((List.pairwise_cons.mp hl.1).1 t ht).le.trans (le_of_not_gt hr)
      have hnil : high (r::l) c = [] := by
        unfold high
        rw [List.filter_eq_nil_iff.mpr (by simpa using hle), List.map_nil]
      rw [hnil, Good]
      intro a ha
      have hv : Levels ((r::l).map (· / c)) := by
        refine ⟨List.pairwise_map.mpr (hl.1.imp fun h => div_lt_div_of_pos_right h hc), ?_⟩
        intro t ht
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
        exact ⟨div_pos (hl.2 s hs).1 hc, (div_le_one hc).mpr (hle s hs)⟩
      have he := (low_scaled hp ha hc hc' hl hle).eventually hv
      exact (he.and (covers a ha)).mono fun _ h => h.1 h.2

lemma Good.blend (hp : Good l P) (hl : Levels l) (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ a in U, ∀ᶠ b in U, P (blend a b c) := by
  refine (high_scaled hp hl hc hc').eventually ⟨?_,?_⟩
  · exact List.pairwise_map.mpr ((hl.1.filter _).imp fun h =>
      div_lt_div_of_pos_right (sub_lt_sub_right h c) (sub_pos.mpr hc'))
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hs,hcs⟩ := List.mem_filter.mp hs
    exact ⟨div_pos (sub_pos.mpr (of_decide_eq_true hcs)) (sub_pos.mpr hc'),
      (div_le_one (sub_pos.mpr hc')).mpr (by linarith [(hl.2 _ hs).2])⟩

def grid (q : ℝ) : ℕ → List ℝ
  | 0 => []
  | n+1 => ((n:ℝ)+1)/q :: grid q n

lemma grid_mem {q : ℝ} {n : ℕ} : r ∈ grid q n ↔ ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ (k:ℝ)/q = r := by
  induction n with
  | zero => simp [grid]
  | succ n ih =>
    rw [grid, List.mem_cons, ih]
    constructor
    · rintro (rfl|⟨k,hk,hk',he⟩)
      · exact ⟨n+1, by omega, le_rfl, by simp⟩
      · exact ⟨k,hk,by omega,he⟩
    · rintro ⟨k,hk,hk',rfl⟩
      by_cases he : k = n+1
      · left; simp [he]
      · exact .inr ⟨k,hk,by omega,rfl⟩

lemma grid_levels {q : ℝ} {n : ℕ} (hq : 0 < q) (hn : n ≤ q) : Levels (grid q n) := by
  constructor
  · induction n with
    | zero => simp [grid]
    | succ n ih =>
      push_cast at hn
      refine List.pairwise_cons.mpr ⟨?_, ih (by linarith)⟩
      intro r hr
      obtain ⟨k,_,hk,rfl⟩ := grid_mem.mp hr
      exact div_lt_div_of_pos_right (by linarith [show (k:ℝ) ≤ n by exact_mod_cast hk]) hq
  · intro r hr
    obtain ⟨k,hk,hk',rfl⟩ := grid_mem.mp hr
    exact ⟨by positivity, (div_le_one hq).mpr ((Nat.cast_le.mpr hk').trans hn)⟩

lemma grid_close {n : ℕ} (hn : 0 < (n:ℝ)) (ha : Mask a) (hb : Mask b)
    (he : ∀ r ∈ grid n n, ∀ i, r ≤ a i ↔ r ≤ b i) : Box (a-b) (1/n) := by
  have step (x y : ℝ) (hx : x ≤ 1) (hy : 0 ≤ y)
      (h : ∀ r ∈ grid n n, r ≤ x → r ≤ y) : x-y ≤ 1/n := by
    by_contra! hh
    rw [div_lt_iff₀ hn] at hh
    let k := ⌊y*n⌋₊ + 1
    have hlo : y*n < k := by simpa [k] using Nat.lt_floor_add_one (y*n)
    have hhi : (k:ℝ) ≤ x*n := by
      unfold k; push_cast; linarith [Nat.floor_le (mul_nonneg hy hn.le)]
    have hkn : k ≤ n := Nat.cast_le (α := ℝ) |>.mp (by nlinarith)
    exact hlo.not_ge ((div_le_iff₀ hn).mp (h _ (grid_mem.mpr ⟨k,Nat.succ_pos _,hkn,rfl⟩)
      ((div_le_iff₀ hn).mpr hhi)))
  exact fun i => abs_sub_le_iff.mpr ⟨step _ _ (ha.unit i).2 (hb.unit i).1 fun _ hr => (he _ hr i).mp,
    step _ _ (hb.unit i).2 (ha.unit i).1 fun _ hr => (he _ hr i).mpr⟩

theorem blend_near (hp : ∀ᶠ m in U, P m) (hc : 0 < c) (hc' : c < 1) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ a in U, ∀ᶠ b in U, ∃ m, P m ∧ Box (blend a b c - m) δ := by
  obtain ⟨q,hq⟩ := exists_nat_one_div_lt hd
  let n := q+1
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  have h₀ : 1/(n:ℝ) ≤ δ := by simpa [n] using hq.le
  have hl := grid_levels (n := n) hn le_rfl
  have hg := split_good (grid n n) (fun m => ¬P m) (fun x => ∃ m, P m ∧ Box (x-m) δ)
    (fun m x hm hx he => or_iff_not_imp_left.mpr fun h =>
      ⟨m, not_not.mp h, ((grid_close hn hm hx he).symm).mono h₀⟩)
  exact (hg.resolve_left fun h => by
    obtain ⟨_,hnp,hp'⟩ := ((h.eventually hl).and hp).exists
    exact hnp hp').blend hl hc hc'

end DirectTwo.Factor
