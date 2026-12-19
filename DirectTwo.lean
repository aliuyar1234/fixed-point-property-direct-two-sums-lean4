module

public import DirectTwo.Factor
public import DirectTwo.Square
public import DirectTwo.Triangular

/-! Negative answer to the direct 2-sum question, arXiv:2610.10928v1, p. 19. -/

@[expose] public section
namespace DirectTwo
open Factor

/-- Even equal summands suffice. The individual FPP is proved in `Factor`,
and the obstruction for the 2-sum is proved in `Square`. -/
theorem counterexample : FullFPP (X family) ∧ ¬ FullFPP (WithLp 2 (X family × X family)) :=
  ⟨factor_fpp, square_fails family⟩

/-- Preservation for real Banach spaces, restricted to universe zero. -/
def Preservation : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
    FullFPP E → FullFPP F → FullFPP (WithLp 2 (E × F))

theorem refutation : ¬ Preservation := fun preserve =>
  counterexample.2 (preserve _ _ counterexample.1 counterexample.1)

/-- The same first summand works for all infinite-dimensional partners. -/
theorem every_infinite_partner : FullFPP (X family) ∧
    ∀ (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
      ¬ FiniteDimensional ℝ Y → ¬ FullFPP (WithLp 2 (X family × Y)) :=
  ⟨factor_fpp, fun _ _ _ _ => sum_fails family⟩

end DirectTwo
