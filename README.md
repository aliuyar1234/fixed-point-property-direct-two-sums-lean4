> **Preprint DOI:** [10.5281/zenodo.25418348](https://doi.org/10.5281/zenodo.25418348) · **PDF:** [PAPER.pdf](PAPER.pdf) · **Web page:** https://aliuyar.dev/math/fixed-point-property-direct-two-sums/

# The fixed point property can fail in a direct 2-sum

**R2-01C. Negative answer** to the question at the end of [Domínguez Benavides, Japón and Lin, p. 19](https://arxiv.org/pdf/2610.10928v1#page=19). One renorming $X$ of real $c_0$ has the full fixed point property (FPP), whereas $X\oplus_2 X$ does not. In fact $X\oplus_2 Y$ fails the FPP for every infinite-dimensional real Banach space $Y$.

[Manuscript](PAPER.tex) · [Factor proof](factor.tex) · [Theorems](DirectTwo.lean) · [Expanded statement](Audit.lean)

The first three pages give the counterexample and the stronger theorem. The appendix proves the factor result for the norm used here. There is no weak compactness or basis hypothesis. The example concerns the full FPP only.

## How to check the claim

Start with `negative_answer` in [Audit.lean](Audit.lean). Its statement uses only Lean and Mathlib constants. It asks for a complete real normed space with the FPP on **all** nonempty norm-closed bounded convex subsets, together with a set and map violating the FPP on its square. The distance formula includes the square root and both coordinate norms. `WithLp 2 (E × E)` is Mathlib's product with this norm, not the default maximum norm. The maps act on subtypes and need no extension outside their domains.

| Claim | Lean entry points |
| :--- | :--- |
| Norm, equivalence bounds, completeness | [Renorm](DirectTwo/Renorm.lean): `gauge`, `le_gauge`, `gauge_le`, `X` |
| One factor has the full FPP | [Factor](DirectTwo/Factor.lean): `Factor.factor_fpp` for `X Factor.family` |
| Sparse copy with squared error at most $2\|Wx\|_\infty^2/25$ | [Sparse](DirectTwo/Sparse.lean): `sees`, `sparse_test`, `sparse_upper` |
| Closed graph domain and fixed-point-free shift | [Shift](DirectTwo/Shift.lean): `FullFPP`, `shift_obstruction` |
| Equal summands | [Square](DirectTwo/Square.lean): `graph_lower`, `graph_upper`, `graph_shift`, `square_fails` |
| Arbitrary infinite-dimensional partner | [Triangular](DirectTwo/Triangular.lean): `triangular_exists`, `weighted_le`, `H_shift`, `sum_fails` |
| Conclusion | [DirectTwo](DirectTwo.lean): `counterexample`, `refutation`, `every_infinite_partner` |

The graph argument works for **any** sequence of finite tests of mass at most two in the outer norm. The FPP proof uses one particular sequence. Both proofs use the same instance of `X`. In particular, `refutation` instantiates both quantified spaces with the very same witness. Restricting `Preservation` to universe zero is sufficient to refute a universal assertion; `every_infinite_partner` allows arbitrary universes for the partner.

## The positive factor is a theorem, not an assumption

The norm and factor argument are due to [Cleon S. Barroso, arXiv:2612.25339v1](https://arxiv.org/pdf/2612.25339v1), Theorem 1.1, formulas (2.3)–(2.7) and proof on p. 18. We use $\eta=1/50$ and number from zero, so $b_j=2^{-j}/100$ and $d_k=2^{-(k+1)^2}$. The argument needs the specific formula for this norm. This implementation adapts the mathematics in §§2–7 independently of the author's Lean project described in §8. It does not check that project or all the additional results of the paper.

| Appendix | Files in [DirectTwo/Factor](DirectTwo/Factor) | What to verify |
| :--- | :--- | :--- |
| A.1 | `Tests`, `Balls`, `Compact` | All rational finite tests of mass at most one recur arbitrarily late. Both signs occur. Closed balls are coordinatewise closed. Local centers and a finite cover imply normal structure, then minimality gives a fixed point. |
| A.2 | `Cuts`, `Blend`, `Average`, `Extension` | Finite lists of cuts use iterated ultrafilters in descending level order. Combining two masks preserves the finite-cut laws. Approximation by actual domain points makes the extension agree with the original map. |
| A.3 | `Tail`, `Compare` | The tail gap follows from the triangle inequality between the exterior fixed point and the image of a domain point. Two comparisons give control of the inner tests. |
| A.4 | `Rigidity`, `Return` | Subdivision into $2^{k(k+1)}$ pieces isolates the $k$-th test. Rational two-coordinate tests force collinearity. An exterior fixed point forces every point of the original domain to be fixed. |

The shift is classical (Barroso, pp. 1–2). The step for the sum is the sparse estimate and the extra component that absorbs its error. The positive result on p. 20 of the question paper, Theorem 5.5, uses a specific renorming of $\ell_1$ with $\ell_2$. Our first factor is different. The weak noncompactness observation and the reference to Browder for $\ell_2$ are not needed by the formal proof. No competing solution was identified in the literature and tracker checks on 19 December 2026. This is a local draft for independent review, with no claim of priority.

## Reproduce the proof

Run in this directory with [Elan](https://github.com/leanprover/elan) on `PATH`. The toolchain and manifest pin Lean 4.37.0 and Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The first command after `export` fetches compiled dependencies and can be omitted for a source build.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get Mathlib.Analysis.Normed.Lp.ProdLp \
  Mathlib.Analysis.Normed.Module.Convex Mathlib.Topology.ContinuousMap.ZeroAtInfty \
  Mathlib.Analysis.Normed.Module.HahnBanach Mathlib.Data.Finsupp.Encodable \
  Mathlib.Data.Finset.Sort
lake build
lake env lean Audit.lean
```

The build treats warnings as errors. All six axiom reports list exactly `propext`, `Classical.choice`, `Quot.sound`. No additional mathematical axiom, unproved lemma or external project is required. To typeset the paper with LaTeX, run `pdflatex -halt-on-error PAPER.tex` twice.

For a second check, replay the modules with one worker, then export the six declarations and their dependencies. The fresh replay includes the imported library and can take several minutes. The export tools and independent checkers below are optional for a normal build.

```sh
export LEAN_NUM_THREADS=1
lake env leanchecker -v DirectTwo Audit
lake env leanchecker --fresh -v Audit
lake env leanexport Audit -- negative_answer DirectTwo.refutation \
  DirectTwo.every_infinite_partner DirectTwo.counterexample \
  DirectTwo.square_fails DirectTwo.Factor.factor_fpp > .lake/direct-two.ndjson
lake env leanchecker-paranoid --from-export .lake/direct-two.ndjson
lake env nanoda_bin nanoda.json < .lake/direct-two.ndjson
lake env lean4lean --import .lake/direct-two.ndjson
lake env con-ron --verified --jobs=1 .lake/direct-two.ndjson
lake env con-leche --verified --jobs=1 .lake/direct-two.ndjson
```

All 19 project modules replayed, followed by a fresh replay of `Audit`. Of 74 constants in the type of `negative_answer`, none belongs to the project. The export in format 3.1.0 contained 132,519,227 bytes (SHA-256 `6b3a57b7f331c06118c7f1801a5968628f8db0f613fba966efe3e58fd4eafbbf`).

The default kernel accepted the export. Nanoda checked 25,462 declarations, with unlisted axioms configured as hard errors. Lean4Lean checked 23,958 declarations. Con-Ron and Con-Leche each accepted 23,961 declarations in verified mode. The checkers count declarations differently.

A second build started from an archive of the project sources, with no project objects and the same cached dependencies. All 110 project Lean outputs and the proof export matched byte for byte. A separate statement check accepted the original type and rejected 15 altered types, including a 1-sum, omitted domain conditions, missing second coordinates and a reversed fixed-point conclusion. These checks test exact type matching, not the truth of the altered propositions.
