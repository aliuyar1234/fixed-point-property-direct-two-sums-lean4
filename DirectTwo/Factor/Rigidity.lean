module

public import DirectTwo.Factor.Tests

/-! Barroso, Proposition 7.1. Subdividing a chord at the scale of the k-th test
suppresses all earlier tests. All later ones have negligible weight. -/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace DirectTwo.Factor

def pieces (k : ℕ) : ℕ := 2^(k*(k+1))

lemma pieces_pos (k : ℕ) : (0:ℝ) < pieces k := by unfold pieces; positivity

lemma early {j k : ℕ} (h : j < k) : 1 ≤ δ j * (1/2)^k * pieces k := by
  have hi : (j+1)^2 + k ≤ k*(k+1) := by nlinarith
  unfold pieces δ
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num) hi) (by positivity))
  rw [← mul_pow]; norm_num

lemma current (k : ℕ) : δ k * pieces k ≤ (1/2)^k := by
  unfold pieces δ
  rw [Nat.cast_pow, Nat.cast_ofNat, show (k+1)^2 = k+1+k*(k+1) by ring,
    pow_add, mul_assoc, ← mul_pow]
  norm_num
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

lemma later {j k : ℕ} (h : k < j) : δ j ≤ δ k * (1/2)^k := by
  unfold δ
  rw [← pow_add]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)

variable {B D R r : ℝ} {u v x y z : V} {k : ℕ}

lemma isolate (hu : Box u B) (hD : 0 < D) (hsmall : (1/2)^k * (2*B) ≤ D) (j : ℕ) :
    δ j * |(g j).eval u| ≤ δ j ^ 2 * pieces k * D +
      δ k * (|(g k).eval u| + (1/2)^k * (2*B)) := by
  have hb := hu.nonneg
  have hp := δ_pos k
  have hb' := (g j).bound u hb (fun i _ => hu i)
  rcases lt_trichotomy j k with he|he|he
  · have h₁ := mul_le_mul_of_nonneg_right (early he) (show 0 ≤ 2*B by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hsmall (mul_nonneg (δ_pos j).le (pieces_pos k).le)
    have h₃ : |(g j).eval u| ≤ δ j * pieces k * D := by linarith only [h₁,h₂,hb']
    apply le_add_of_le_of_nonneg _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h₃ (δ_pos j).le]
  · subst j
    rw [mul_add]
    exact le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_right (by positivity))
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_add,← mul_assoc]
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul (later he) hb' (abs_nonneg _) (by positivity))

lemma step_level (hu : Box u B) (hD : 0 < D) (hsmall : (1/2)^k * (2*B) ≤ D)
    (hv : (pieces k : ℝ) • v = u) : Level middle v D
      (D + δ k * (|(g k).eval u| + (1/2)^k * (2*B)) / pieces k) := by
  have hp := pieces_pos k
  have hb := hu.nonneg
  have hk := δ_pos k
  refine ⟨le_add_of_nonneg_right (by positivity), fun j => ?_⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ hp]
  have hj := isolate hu hD hsmall j
  simp only [← hv, map_smul, smul_eq_mul, abs_mul, abs_of_pos hp] at hj ⊢
  simp only [middle]
  linarith only [hj]

variable {C : Set V} {F : V → V} {d : Domain C R}

lemma Exterior.chord (e : Exterior d family F z r) (hx : x ∈ Cap C z r) (hy : y ∈ Cap C z r)
    (hb : Box (x-y) B) (hsmall : (1/2)^k * (2*B) ≤ r/64) :
    |(g k).eval (F x-F y)| ≤ |(g k).eval (x-y)| + (1/2)^k * (2*B+r/64) := by
  let w := fun i : ℕ => x - ((i:ℝ)/pieces k) • (x-y)
  have hp := pieces_pos k
  have hr := e.tail.pos
  have hm {i : ℕ} (hi : i ≤ pieces k) : w i ∈ Cap C z r := by
    have he : (i:ℝ)/pieces k ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hi)
    rw [show w i = (1-(i:ℝ)/pieces k) • x + ((i:ℝ)/pieces k) • y by unfold w; module]
    exact cap_convex d.cv hx hy (sub_nonneg.mpr he) (by positivity) (by ring)
  let b := |(g k).eval (x-y)| + (1/2)^k * (2*B+r/64)
  have step {i : ℕ} (hi : i < pieces k) :
      dist ((g k).eval (F (w i))) ((g k).eval (F (w (i+1)))) ≤ b / pieces k := by
    have hw : (pieces k : ℝ) • (w i - w (i+1)) = x-y := by
      unfold w
      rw [smul_sub,smul_sub (pieces k : ℝ) x,smul_sub (pieces k : ℝ) x,smul_smul,smul_smul,
        mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne',Nat.cast_succ]
      module
    have ht := (e.compare family_link (hm hi.le) (hm hi) (step_level hb (by positivity) hsmall hw)).2 k
    simp only [middle] at ht
    rw [← sub_le_iff_le_add', le_div_iff₀ hp] at ht
    rw [Real.dist_eq,← map_sub,le_div_iff₀ hp]
    apply le_of_mul_le_mul_left _ (δ_pos k)
    unfold b
    linarith only [ht,mul_le_mul_of_nonneg_left (current k) (show 0 ≤ δ k * (r/64) from
      mul_nonneg (δ_pos k).le (by positivity))]
  have hs := dist_le_range_sum_of_dist_le (f := fun i => (g k).eval (F (w i)))
    (d := fun _ => b / pieces k) (pieces k) step
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne',Real.dist_eq,
    ← map_sub,show w 0 = x by simp [w],show w (pieces k) = y by simp [w,hp.ne']] at hs
  exact hs

lemma Exterior.pair (e : Exterior d family F z r) (hx : x ∈ Cap C z r) (hy : y ∈ Cap C z r)
    (i j : ℕ) (s : ℝ) : |(F x-F y) j - s * (F x-F y) i| ≤ |(x-y) j - s * (x-y) i| := by
  refine Rat.denseRange_cast.induction_on (p := fun t : ℝ =>
    |(F x-F y) j - t * (F x-F y) i| ≤ |(x-y) j - t * (x-y) i|) s
      (isClosed_le (by fun_prop) (by fun_prop)) (fun q => ?_)
  have hp : 0 < 1 + |(q:ℝ)| := by positivity
  apply (div_le_div_iff_of_pos_right hp).mp
  rw [← abs_of_pos hp, ← abs_div, ← abs_div]
  apply le_of_forall_pos_le_add
  intro ε hε
  let B := r/256 + r/256
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (((hz.mul_const (2*B)).eventually_lt_const
    (show 0 * (2*B) < r/64 by linarith [e.tail.pos])).and
    ((hz.mul_const (2*B+r/64)).eventually_lt_const (show 0 * (2*B+r/64) < ε by linarith)))
  obtain ⟨k,hk,he⟩ := pair_late i j q n
  rw [← he,← he]
  exact (e.chord hx hy (hx.2.tri hy.2.symm) (hn k hk).1.le).trans
    (add_le_add_right (hn k hk).2.le _)

theorem Exterior.scalar (e : Exterior d family F z r) (hx : x ∈ Cap C z r) (hy : y ∈ Cap C z r) :
    ∃ μ : ℝ, |μ| ≤ 1 ∧ F x-F y = μ • (x-y) := by
  by_cases he : x = y
  · exact ⟨0,by norm_num,by simp [he]⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show x-y ≠ 0 from sub_ne_zero.mpr he)
  change (x-y) i ≠ 0 at hi
  refine ⟨(F x-F y) i/(x-y) i, ?_, ?_⟩
  · rw [abs_div,div_le_one (abs_pos.mpr hi)]
    simpa using e.pair hx hy i i 0
  funext j
  have hj := e.pair hx hy i j ((x-y) j/(x-y) i)
  rw [div_mul_cancel₀ _ hi,sub_self,abs_zero,abs_nonpos_iff,sub_eq_zero] at hj
  rw [Pi.smul_apply,smul_eq_mul,hj]
  ring

end DirectTwo.Factor
