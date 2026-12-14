# 4D Symplectic Monge–Ampère Algebraic Prolongation (`sma4d-classification`)

Pure-Mathlib Lean 4 (`v4.36.0`) formalization of the companion manuscript:

> K. Josefsson, *Algebraic prolongation of integrable symplectic Monge–Ampère equations in four dimensions: binary quartics, Petrov types, and the six Doubrov–Ferapontov normal forms* ([`paper/sma4d-algebraic-prolongation.pdf`](paper/sma4d-algebraic-prolongation.pdf)).

All six flagship Comparator statements in [`Challenge.lean`](Challenge.lean) are proved unconditionally in [`Solution.lean`](Solution.lean) over an arbitrary algebraically closed field $K$ of characteristic $0$ (and Theorem 1.2(iii) and Proposition 8.2 over any field of characteristic $0$), using only the three standard Lean foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `native_decide`, and zero external computer-algebra trust.

## Main Formalized Results (`comparator.json`)

| Manuscript Statement | Comparator Declaration (`Challenge.lean`) | Mathematical Content |
|---|---|---|
| **Theorem 1.1** | `Sma4DChallenge.thm_1_1_prolongation_normal_form` | Fourth-order algebraic prolongation of the formal three-phase Gibbons–Tsarev test on $\operatorname{LG}(4, 8)$: for every formally GT-integrable 4D SMA hypersurface $X = \{F = 0\}$ and every nondegenerate point $p \in X^{\mathrm{nd}}$, there exist a binary quartic $M$ and $g \in \operatorname{Sp}(8, K)$ with $g(p) = L_0$ and $g(X) = X_M$, where $F_M(U) = \operatorname{tr}(G_0 U) + W_M(U) - \frac{1}{4} I(M) e_3(G_0 U) - J(M) \det U$. |
| **Theorem 1.2(i)–(ii)** | `Sma4DChallenge.thm_1_2_homogeneity_and_invariant` | Unconditional formal GT-integrability of every $X_M$ (without citing [DF10]), transitivity of $\operatorname{Stab}_{\operatorname{Sp}(8, K)}(X_M)$ (and $\operatorname{Stab}_{\operatorname{Sp}(8, K)}(X)$) on the nondegenerate locus $X^{\mathrm{nd}}$, and completeness of the $\operatorname{GL}_2(K)$-orbit invariant: $\operatorname{SpEquiv}(F_M, F_{M'}) \iff \operatorname{GL2Equiv}(M, M')$. |
| **Theorem 1.2(iii)** | `Sma4DChallenge.thm_1_2_lie_symmetry_dimension` | Exact infinitesimal / Lie-algebra stabilizer dimension $\dim_K \mathfrak{stab}_{\mathfrak{sp}(8, K)}(X_M) = 12 + \dim_K \mathfrak{stab}_{\mathfrak{gl}(2, K)}(M)$, taking the six Petrov-type values $16, 14, 13, 13, 12, 12$ for types $O, N, III, D, II, I$ (matching Kruglikov–Morozov). |
| **Theorem 1.3 (realization)** | `Sma4DChallenge.thm_1_3_six_df_realization` | Unconditional formal GT-integrability of all six Doubrov–Ferapontov normal forms (linear wave, second heavenly, modified heavenly, first heavenly, Husain, and general heavenly) and explicit $\operatorname{Sp}(8, K)$-equivalences to $F_M$ for every Petrov type and every type-$I$ modulus $\mu$ ($1 - 9\mu^2 \neq 0$). |
| **Theorem 1.3 (classification)** | `Sma4DChallenge.thm_1_3_six_df_classification` | Exhaustive classification of all formally GT-integrable 4D SMA hypersurfaces into the six Doubrov–Ferapontov equations, pairwise $\operatorname{Sp}(8, K)$-inequivalence of all six Petrov families, and exact $S_3$ projective permutation modulus for the general heavenly family $(\alpha : \beta : -(\alpha + \beta))$. |
| **Proposition 8.2** | `Sma4DChallenge.prop_8_2_explicit_cone_symmetries` | Kernel-verified polynomial identity $Z_\kappa \cdot F_M = 0$ for the explicit $\mathfrak{sp}(8, K)$ cone symmetries $Z_\kappa$ identically in $U$, $\kappa$, and $M$. |

## Scope Note

The predicate `IsGTIntegrable F` formalizes the purely algebraic three-phase Gibbons–Tsarev polynomial test $P_U(x, y, z) = 0$ on all null triples at every nondegenerate point of the Plücker hyperplane section $\{F = 0\} \subset \operatorname{LG}(4, 8)$ (Definition 2.2 of the manuscript). The background PDE equivalence between hydrodynamic-reduction integrability of second-order 4D PDEs and the formal algebraic Gibbons–Tsarev test (cited from Doubrov–Ferapontov [DF10], Ferapontov–Kruglikov–Novikov [FKN21], and [Jos26]) is external PDE context; within the formal algebraic framework, every result — including unconditional GT-integrability of all universal models $X_M$ and all six Doubrov–Ferapontov normal forms — is proved unconditionally in Lean.

For Theorem 1.2(iii), the formalization proves the exact vector-space dimension of the infinitesimal Lie-algebra stabilizer $\mathfrak{stab}_{\mathfrak{sp}(8, K)}(X_M) \subset \mathfrak{sp}(8, K)$ (`lieStabSp8`), matching the Lie-algebra symmetry dimensions of Kruglikov–Morozov [KM14].

## Repository Layout

- [`Challenge.lean`](Challenge.lean) — standalone Mathlib-only Comparator challenge file (zero local project imports).
- [`Solution.lean`](Solution.lean) — Comparator solution matching `Challenge.lean` identically and bridging privately to `Sma4D.*`.
- [`comparator.json`](comparator.json) — Palomar / `lake comparator` configuration targeting all six flagship theorems.
- [`formalization.yaml`](formalization.yaml) — Palomar Registry `v0.4` metadata and 1-to-1 manuscript alignment.
- [`Sma4D/Defs.lean`](Sma4D/Defs.lean) — spinor coordinates, binary quartics, Plücker forms on $\operatorname{LG}(4, 8)$, universal normal form $F_M$, algebraic jets, Gibbons–Tsarev test, $\mathfrak{sp}(8, K)$ action, and the six Doubrov–Ferapontov equations.
- [`Sma4D/SpinorCalculus.lean`](Sma4D/SpinorCalculus.lean) — spinor decomposition of quadratic minor forms, $\widehat{M}$ Cayley–Hamilton identity, and quadratic binary-quartic identities.
- [`Sma4D/SymplecticCharts.lean`](Sma4D/SymplecticCharts.lean) — $\operatorname{Sp}(8, K)$ chart atlas (partial Legendre transforms, shears, translations, congruences) and affine decomposition of Plücker forms.
- [`Sma4D/GTInvariance.lean`](Sma4D/GTInvariance.lean) — symplectic invariance of the Gibbons–Tsarev test and unconditional transitivity-to-integrability bridge.
- [`Sma4D/Prolongation.lean`](Sma4D/Prolongation.lean) — second-, third-, and fourth-order algebraic prolongation (**Theorem 1.1**).
- [`Sma4D/Symmetries.lean`](Sma4D/Symmetries.lean) — explicit cone symmetries $Z_\kappa \cdot F_M = 0$ (**Proposition 8.2**), $\operatorname{GL}_2(K)$-orbit invariance, and isotropy at $L_0$ (**Proposition 7.1**).
- [`Sma4D/LieDimension.lean`](Sma4D/LieDimension.lean) — Lie-algebra stabilizer exact sequence and exact dimensions $16, 14, 13, 13, 12, 12$ (**Theorem 1.2(iii)**).
- [`Sma4D/DFTransitivityA.lean`](Sma4D/DFTransitivityA.lean), [`Sma4D/DFTransitivityB.lean`](Sma4D/DFTransitivityB.lean), [`Sma4D/DFTransitivityC.lean`](Sma4D/DFTransitivityC.lean) — direct global $\operatorname{Sp}(8, K)$-stabilizer transitivity on $X^{\mathrm{nd}}$ for all six Doubrov–Ferapontov normal forms.
- [`Sma4D/BinaryQuartics.lean`](Sma4D/BinaryQuartics.lean) — $\operatorname{GL}_2(K)$-orbit classification of binary quartics into the six Petrov types and exact $S_3$ cross-ratio modulus.
- [`Sma4D/PetrovNormalForms.lean`](Sma4D/PetrovNormalForms.lean) — explicit $\operatorname{Sp}(8, K)$-equivalences to all six Doubrov–Ferapontov equations, homogeneity, unconditional GT-integrability, and the Petrov bijection (**Theorems 1.2(i)–(ii) and 1.3**).
- [`paper/sma4d-algebraic-prolongation.tex`](paper/sma4d-algebraic-prolongation.tex) and [`paper/sma4d-algebraic-prolongation.pdf`](paper/sma4d-algebraic-prolongation.pdf) — companion manuscript.

## Building and Verification

```bash
lake exe cache get
lake build Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
bash scripts/verify-comparator.sh
```
