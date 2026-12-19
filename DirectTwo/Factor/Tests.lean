module

public import DirectTwo.Factor.Compare
public import Mathlib.Data.Finsupp.Encodable

/-! The two families of finite tests in Barroso (2.3)–(2.6).
The enumeration is immaterial, subject to recurrence of the inner family. -/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace DirectTwo.Factor

abbrev Seed := {u : ℕ →₀ ℚ // ∑ i ∈ u.support, |(u i : ℝ)| ≤ 1}

instance : Nonempty Seed := ⟨0, by simp⟩

def seed (k : ℕ) : Seed := (exists_surjective_nat Seed).choose k.unpair.1

def g (k : ℕ) : Test where
  supp := (seed k).val.support
  coeff i := (seed k).val i
  mass := (seed k).property.trans (by norm_num)

lemma late (u : Seed) (n : ℕ) : ∃ k ≥ n, seed k = u := by
  obtain ⟨i,hi⟩ := (exists_surjective_nat Seed).choose_spec u
  exact ⟨Nat.pair i n, Nat.right_le_pair i n, by simpa [seed, Nat.unpair_pair] using hi⟩

lemma pair_late (i j : ℕ) (q : ℚ) (n : ℕ) : ∃ k ≥ n, ∀ x : V,
    (g k).eval x = (x j - q * x i) / (1 + |(q : ℝ)|) := by
  let u := Finsupp.single j (1/(1+|q|)) - Finsupp.single i (q/(1+|q|))
  have hu : u.support ⊆ ({j,i} : Finset ℕ) := by
    apply Finsupp.support_sub.trans
    simpa using Finset.union_subset_union
      (Finsupp.support_single_subset (a := j) (b := 1/(1+|q|)))
      (Finsupp.support_single_subset (a := i) (b := q/(1+|q|)))
  have hp : (0:ℝ) < 1+|(q:ℝ)| := by positivity
  have hc (l : ℕ) : (u l : ℝ) = (if l = j then 1/(1+|(q:ℝ)|) else 0) -
      (if l = i then (q:ℝ)/(1+|(q:ℝ)|) else 0) := by
    simp [u, Finsupp.single_apply, apply_ite Rat.cast]
  have hm : ∑ l ∈ u.support, |(u l : ℝ)| ≤ 1 := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => abs_nonneg _)).trans
    simp_rw [hc]
    apply (Finset.sum_le_sum fun _ _ => abs_sub _ _).trans
    simp [Finset.sum_add_distrib, abs_ite, abs_div, abs_of_pos hp]
    rw [← one_div, ← add_div, div_self hp.ne']
  obtain ⟨k,hk,he⟩ := late ⟨u,hm⟩ n
  refine ⟨k,hk,fun x => ?_⟩
  change ∑ l ∈ (seed k).val.support, ((seed k).val l : ℝ) * x l = _
  rw [he]
  change ∑ l ∈ u.support, (u l : ℝ) * x l = _
  rw [Finset.sum_subset hu (fun l _ hl => by simp [Finsupp.notMem_support_iff.mp hl])]
  simp [hc,sub_mul,ite_mul,Finset.sum_sub_distrib]
  ring

def δ (k : ℕ) : ℝ := (1/2 : ℝ)^((k+1)^2)

lemma δ_pos (k : ℕ) : 0 < δ k := by unfold δ; positivity

lemma δ_le (k : ℕ) : δ k ≤ 1/2 := by
  simpa only [δ,pow_one] using pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num) (Nat.one_le_pow 2 (k+1) (by omega))

lemma δ_zero : Tendsto δ atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).comp
    (tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
      tendsto_id)

def middle : Layer where
  t := g
  s k := 1 - δ k ^ 2
  w := δ
  s_pos k := by nlinarith [δ_pos k,δ_le k]
  s_le k := sub_le_self _ (sq_nonneg _)
  w_pos := δ_pos
  small := δ_zero

def signed (i k : ℕ) (b : Bool) : Test where
  supp := insert i (g k).supp
  coeff l := (if l = i then middle.s k else 0) + (if b then δ k else -δ k) * (g k).coeff l
  mass := by
    apply (Finset.sum_le_sum fun _ _ => abs_add_le _ _).trans
    have he : ∑ l ∈ (g k).supp, |(g k).coeff l| = ∑ l ∈ insert i (g k).supp, |(g k).coeff l| := by
      apply Finset.sum_subset (Finset.subset_insert _ _)
      intro l _ hl
      simp [g,Finsupp.notMem_support_iff.mp hl]
    have hb : |if b then δ k else -δ k| = δ k := by cases b <;> simp [(δ_pos k).le]
    simp only [Finset.sum_add_distrib, abs_ite (a := middle.s k), abs_zero,
      Finset.sum_ite_eq', Finset.mem_insert_self, ite_true, abs_of_pos (middle.s_pos k),
      abs_mul, hb, ← Finset.mul_sum, ← he]
    linarith only [middle.s_le k, mul_le_mul_of_nonneg_left (g k).mass (δ_pos k).le, δ_le k]

lemma signed_eval (i k : ℕ) (b : Bool) (x : V) : (signed i k b).eval x =
    middle.s k * x i + (if b then δ k else -δ k) * (g k).eval x := by
  have he : ∑ l ∈ (g k).supp, (g k).coeff l * x l =
      ∑ l ∈ insert i (g k).supp, (g k).coeff l * x l := by
    apply Finset.sum_subset (Finset.subset_insert _ _)
    intro l _ hl
    simp [g,Finsupp.notMem_support_iff.mp hl]
  simp [Test.eval,signed,add_mul,ite_mul,Finset.sum_add_distrib,he,Finset.mul_sum,mul_assoc]

def family (n : ℕ) : Test :=
  let p := (exists_surjective_nat (ℕ × ℕ × Bool)).choose n
  signed p.1 p.2.1 p.2.2

lemma both_signs {a b c : ℝ} (h₁ : |a+b| ≤ c) (h₂ : |a-b| ≤ c) : |a| + |b| ≤ c := by
  rw [abs_le] at h₁ h₂
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb <;>
    simp only [abs_of_nonneg, abs_of_nonpos, ha, hb] <;> linarith

theorem family_link : Link family middle := by
  intro x a
  constructor
  · intro hx n
    unfold family
    generalize (exists_surjective_nat (ℕ × ℕ × Bool)).choose n = p
    obtain ⟨i,k,b⟩ := p
    rw [signed_eval]
    apply (abs_add_le _ _).trans
    have hb : |if b then δ k else -δ k| = δ k := by cases b <;> simp [(δ_pos k).le]
    rw [abs_mul,abs_mul,abs_of_pos (middle.s_pos _),hb]
    exact hx.2 k i
  intro ht
  have ha (i k : ℕ) (b : Bool) :
      |middle.s k * x i + (if b then δ k else -δ k) * (g k).eval x| ≤ a := by
    obtain ⟨n,hn⟩ := (exists_surjective_nat (ℕ × ℕ × Bool)).choose_spec (i,k,b)
    rw [← signed_eval]; simpa [family,hn] using ht n
  have h (k i : ℕ) : middle.s k * |x i| + δ k * |(g k).eval x| ≤ a := by
    have hh := both_signs (a := middle.s k * x i) (b := δ k * (g k).eval x)
      (by simpa using ha i k true) (by simpa [sub_eq_add_neg] using ha i k false)
    rwa [abs_mul,abs_mul,abs_of_pos (middle.s_pos k),abs_of_pos (δ_pos k)] at hh
  refine ⟨fun i => ?_,h⟩
  have hl : Tendsto (fun k => middle.s k * |x i|) atTop (𝓝 |x i|) := by
    simpa [middle] using ((tendsto_const_nhds (x := (1:ℝ))).sub (δ_zero.pow 2)).mul_const |x i|
  exact le_of_tendsto hl (Eventually.of_forall fun k => (le_add_of_nonneg_right
    (mul_nonneg (δ_pos k).le (abs_nonneg _))).trans (h k i))

end DirectTwo.Factor
