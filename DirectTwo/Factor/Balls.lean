module

public import DirectTwo.Renorm

/-! Coordinatewise closed balls for the two layers in Barroso's construction.
We work in the product topology and only ask for upper bounds on bounded sequences. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace DirectTwo.Factor

abbrev V := ℕ → ℝ

def Box (x : V) (a : ℝ) : Prop := ∀ i, |x i| ≤ a

variable {x y z : V} {a b c r : ℝ}

lemma Box.nonneg (hx : Box x a) : 0 ≤ a := (abs_nonneg _).trans (hx 0)

lemma Box.mono (hx : Box x a) (h : a ≤ b) : Box x b := fun i => (hx i).trans h

lemma Box.neg (hx : Box x a) : Box (-x) a := fun i => by simpa using hx i

lemma Box.symm (hx : Box (x - y) a) : Box (y - x) a := by simpa using hx.neg

lemma Box.add (hx : Box x a) (hy : Box y b) : Box (x + y) (a+b) :=
  fun i => (abs_add_le _ _).trans (add_le_add (hx i) (hy i))

lemma Box.sub (hx : Box x a) (hy : Box y b) : Box (x - y) (a+b) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma Box.smul (hx : Box x a) (t : ℝ) : Box (t • x) (|t| * a) := fun i => by
  simpa only [Pi.smul_apply, smul_eq_mul, abs_mul] using mul_le_mul_of_nonneg_left (hx i) (abs_nonneg t)

lemma Box.smul' (hx : Box x a) (ht : 0 ≤ b) : Box (b • x) (b * a) := by
  simpa only [abs_of_nonneg ht] using hx.smul b

lemma box_closed (a : ℝ) : IsClosed {x : V | Box x a} := by
  unfold Box
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (continuous_apply i).abs continuous_const

lemma box_norm (x : NullSeq) : Box x ‖x‖ := abs_eval_le x

lemma test_cont (h : Test) : Continuous h.eval :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

structure Layer where
  t : ℕ → Test
  s : ℕ → ℝ
  w : ℕ → ℝ
  s_pos : ∀ j, 0 < s j
  s_le : ∀ j, s j ≤ 1
  w_pos : ∀ j, 0 < w j
  small : Tendsto w atTop (𝓝 0)

def outer (h : ℕ → Test) : Layer where
  t := h
  s j := 1 - β j/2
  w := β
  s_pos j := by linarith [β_le j]
  s_le j := by linarith [β_pos j]
  w_pos := β_pos
  small := β_zero

variable {L : Layer}

def Bound (L : Layer) (x : V) (a : ℝ) : Prop := Box x a ∧
  ∀ j i, L.s j * |x i| + L.w j * |(L.t j).eval x| ≤ a

/-- The limit inequalities when the supremum norms tend to d. -/
def Level (L : Layer) (x : V) (d a : ℝ) : Prop := d ≤ a ∧
  ∀ j, L.s j * d + L.w j * |(L.t j).eval x| ≤ a

lemma Level.bound (h : Level L x b a) (hx : Box x b) : Bound L x a :=
  ⟨hx.mono h.1, fun j i => (add_le_add_left (mul_le_mul_of_nonneg_left
    (hx i) (L.s_pos j).le) _).trans (h.2 j)⟩

lemma Bound.mono (hx : Bound L x a) (h : a ≤ b) : Bound L x b :=
  ⟨hx.1.mono h, fun j i => (hx.2 j i).trans h⟩

lemma Bound.neg (hx : Bound L x a) : Bound L (-x) a :=
  ⟨hx.1.neg, fun j i => by simpa using hx.2 j i⟩

lemma Bound.symm (hx : Bound L (x - y) a) : Bound L (y - x) a := by simpa using hx.neg

lemma Bound.smul (hx : Bound L x a) (hc : 0 ≤ c) : Bound L (c • x) (c*a) := by
  refine ⟨hx.1.smul' hc, fun j i => ?_⟩
  simp only [Pi.smul_apply, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hc]
  linarith only [mul_le_mul_of_nonneg_left (hx.2 j i) hc]

lemma Bound.add (hx : Bound L x a) (hy : Bound L y b) : Bound L (x + y) (a+b) := by
  refine ⟨hx.1.add hy.1, fun j i => ?_⟩
  rw [Pi.add_apply, map_add]
  linarith only [hx.2 j i, hy.2 j i,
    mul_le_mul_of_nonneg_left (abs_add_le (x i) (y i)) (L.s_pos j).le,
    mul_le_mul_of_nonneg_left (abs_add_le ((L.t j).eval x) ((L.t j).eval y)) (L.w_pos j).le]

lemma bound_closed (L : Layer) (a : ℝ) : IsClosed {x | Bound L x a} := by
  unfold Bound
  rw [Set.ofPred_and, Set.ofPred_forall]
  refine (box_closed a).inter (isClosed_iInter fun j => ?_)
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le ((continuous_const.mul (continuous_apply i).abs).add
    (continuous_const.mul (test_cont (L.t j)).abs)) continuous_const

lemma Box.outer (hx : Box x a) (h : ℕ → Test) : Bound (outer h) x (51/50*a) := by
  refine Level.bound ⟨by linarith [hx.nonneg], fun j => ?_⟩ hx
  change (1 - β j/2)*a + β j * |(h j).eval x| ≤ _
  linarith only [hx.nonneg, mul_le_mul_of_nonneg_right (β_le j) hx.nonneg,
    mul_le_mul_of_nonneg_left ((h j).bound x hx.nonneg (fun i _ => hx i)) (β_pos j).le]

lemma outer_iff (h : ℕ → Test) (f : NullSeq) : Bound (outer h) f a ↔ gauge h f ≤ a := by
  constructor
  · intro hb
    apply ciSup_le
    intro j
    have hp : 0 < 1 - β j/2 := (outer h).s_pos j
    unfold testNorm
    rw [← le_sub_iff_add_le, mul_comm (1-β j/2), ← le_div_iff₀ hp]
    exact sup_le fun i => (le_div_iff₀ hp).mpr (by
      rw [mul_comm, le_sub_iff_add_le]; exact hb.2 j i)
  · intro ha
    refine ⟨(box_norm f).mono ((le_gauge h f).trans ha), fun j i => ?_⟩
    exact (add_le_add_left (mul_le_mul_of_nonneg_left (abs_eval_le f i)
      (outer h |>.s_pos j).le) _).trans ((testNorm_le_gauge h f j).trans ha)

variable {ι : Type*} {p : Filter ι} {f : ι → V}

def Upper (p : Filter ι) (f : ι → V) (a : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in p, Box (f i) (a + ε)

def Lower (p : Filter ι) (f : ι → V) (a : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in p, ¬Box (f i) (a - ε)

def LimitBound (L : Layer) (p : Filter ι) (f : ι → V) (a : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in p, Bound L (f i) (a + ε)

lemma Upper.mono (hf : Upper p f a) (ha : a ≤ b) : Upper p f b := fun ε hε =>
  (hf ε hε).mono fun _ hi => hi.mono (by linarith)

lemma LimitBound.upper (h : LimitBound L p f a) : Upper p f a := fun ε hε =>
  (h ε hε).mono fun _ hi => hi.1

lemma LimitBound.bound [p.NeBot] (h : LimitBound L p f a) (ht : Tendsto f p (𝓝 x)) :
    Bound L x a := by
  have he (ε : ℝ) (hε : 0 < ε) : Bound L x (a+ε) :=
    (bound_closed L _).mem_of_tendsto ht (h ε hε)
  exact ⟨fun i => le_of_forall_pos_le_add fun ε hε => (he ε hε).1 i,
    fun j i => le_of_forall_pos_le_add fun ε hε => (he ε hε).2 j i⟩

/-- The small coefficients give a uniform tail bound; only finitely many tests remain. -/
lemma level_limit (hf : Upper p f b) (ht : Tendsto f p (𝓝 x)) (hl : Level L x b a) :
    LimitBound L p f a := by
  intro ε hε
  have he := (L.small.mul_const (2 * (b+ε/2))).eventually_lt_const
    (show 0 * (2 * (b+ε/2)) < ε/2 by linarith)
  obtain ⟨n, hn⟩ := eventually_atTop.mp he
  have hall : ∀ᶠ i in p, ∀ j ∈ Finset.range n,
      L.w j * |(L.t j).eval (f i)| < L.w j * |(L.t j).eval x| + ε/2 := by
    refine (eventually_all_finset _).mpr fun j _ => ?_
    exact ((((test_cont _).tendsto _).comp ht).abs.const_mul _).eventually_lt_const
      (lt_add_of_pos_right _ (half_pos hε))
  filter_upwards [hf _ (half_pos hε), hall] with i hi halli
  refine ⟨hi.mono (by linarith [hl.1]), fun j k => ?_⟩
  have hk := mul_le_mul_of_nonneg_left (hi k) (L.s_pos j).le
  by_cases hj : j < n
  · linarith only [hk, hl.2 j, halli j (Finset.mem_range.mpr hj),
      mul_le_mul_of_nonneg_right (L.s_le j) hε.le]
  · have hb := (L.t j).bound (f i) hi.nonneg (fun l _ => hi l)
    linarith only [mul_le_mul_of_nonneg_right (L.s_le j) (abs_nonneg (f i k)),
      mul_le_mul_of_nonneg_left hb (L.w_pos j).le, hn j (le_of_not_gt hj), hi k, hl.1]

lemma limit_level [p.NeBot] (hf : Lower p f b) (ht : Tendsto f p (𝓝 x))
    (hu : LimitBound L p f a) (hba : b ≤ a) : Level L x b a := by
  refine ⟨hba, fun j => le_of_forall_pos_le_add fun ε hε => ?_⟩
  have hε' : 0 < ε / 3 := by positivity
  have he : ∀ᶠ i in p, L.w j * |(L.t j).eval x| - ε/3 < L.w j * |(L.t j).eval (f i)| :=
    ((((test_cont _).tendsto _).comp ht).abs.const_mul _).eventually_const_lt
      (sub_lt_self _ hε')
  obtain ⟨i, hi, hi', hi''⟩ := ((hf _ hε').and ((hu _ hε').and he)).exists
  unfold Box at hi
  push Not at hi
  obtain ⟨k, hk⟩ := hi
  linarith only [hi'.2 j k, hi'', mul_le_mul_of_nonneg_left hk.le (L.s_pos j).le,
    mul_le_mul_of_nonneg_right (L.s_le j) hε.le]

end DirectTwo.Factor
