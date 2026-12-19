module

public import Sma4DStatement
import Sma4D.Defs
import Sma4D.Prolongation
import Sma4D.Symmetries
import Sma4D.LieDimension
import Sma4D.BinaryQuartics
import Sma4D.PetrovNormalForms

/-!
# Comparator solution: 4D Symplectic Monge–Ampère Algebraic Prolongation

Proves all six flagship statements of `Challenge.lean` directly from the pure-Mathlib
library under `Sma4D.*` using only standard foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Sma4DChallenge

open Matrix Finset

/-! ## Private Bridge to `Sma4D` -/

section Bridge

private def sp8LieStabEquiv {K : Type*} [Field K] (F : Frame4 K → K) :
    lieStabSp8 F ≃ₗ[K] Sma4D.lieStabSp8 F where
  toFun Z := ⟨⟨Z.1.alpha, Z.1.beta, Z.1.gamma, Z.1.beta_symm, Z.1.gamma_symm⟩, Z.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun Z := ⟨⟨Z.1.alpha, Z.1.beta, Z.1.gamma, Z.1.beta_symm, Z.1.gamma_symm⟩, Z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem finrank_lieStabSp8_eq {K : Type*} [Field K] (F : Frame4 K → K) :
    Module.finrank K (lieStabSp8 F) = Module.finrank K (Sma4D.lieStabSp8 F) :=
  (sp8LieStabEquiv F).finrank_eq

private theorem universalForm_eq {K : Type*} [Field K] (M : BinaryQuartic K) :
    universalForm M = Sma4D.universalForm M := by funext L; rfl

private theorem isGTIntegrable_eq {K : Type*} [Field K] (F : Frame4 K → K) :
    IsGTIntegrable F = Sma4D.IsGTIntegrable F := rfl

private theorem isSpTransitive_eq {K : Type*} [Field K] (F : Frame4 K → K) :
    IsSpTransitive F = Sma4D.IsSpTransitive F := rfl

private theorem spEquiv_eq {K : Type*} [Field K] (F G : Frame4 K → K) :
    SpEquiv F G = Sma4D.SpEquiv F G := rfl

private theorem gl2Equiv_eq {K : Type*} [Field K] (M M' : BinaryQuartic K) :
    GL2Equiv M M' = Sma4D.GL2Equiv M M' := rfl

end Bridge

/-! ## Flagship Theorems (Comparator Targets) -/

/-- **Manuscript Theorem 1.1 (Prolongation and normal form):**
For every formally GT-integrable 4D SMA hyperplane section `X = {F = 0} ⊂ LG(4, 8)` and every
nondegenerate point `p ∈ X^{nd}`, there exist a binary quartic `M`, an element `g ∈ Sp(8, K)`
mapping `p` to `L₀`, and `c ≠ 0` such that `g(X) = X_M` is the universal normal form `F_M = 0`. -/
theorem thm_1_1_prolongation_normal_form {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {F : Frame4 K → K} (hGT : IsGTIntegrable F)
    {p : Frame4 K} (hp : IsNondegenPoint F p) :
    ∃ (M : BinaryQuartic K) (g : symplecticGroup (Fin 4) K) (c : K),
      c ≠ 0 ∧ Matrix.toRows₂ (g.val * p) = 0 ∧
      ∀ L : Frame4 K, IsLagrangian L → F (g⁻¹.val * L) = c * universalForm M L := by
  obtain ⟨M, g₀, c₀, hc₀, hrel₀⟩ := Sma4D.thm_1_1_prolongation_normal_form hGT
  have hrel₀' : ∀ L : Frame4 K, Sma4D.IsLagrangian L →
      Sma4D.universalForm M L = c₀⁻¹ * Sma4D.spPullback g₀ F L := fun L hL ↦ by
    have := congrArg (c₀⁻¹ * ·) (hrel₀ L hL).symm
    simpa [Sma4D.spPullback, ← mul_assoc, inv_mul_cancel₀ hc₀] using this
  have hnd_p' : Sma4D.IsNondegenPoint (Sma4D.universalForm M) (g₀⁻¹.val * p) := by
    rw [Sma4D.isNondegenPoint_scale (inv_ne_zero hc₀) hrel₀', Sma4D.isNondegenPoint_spPullback]
    have hg : g₀.val * (g₀⁻¹.val * p) = p := by
      have : g₀.val * g₀⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel g₀)
      rw [← Matrix.mul_assoc, this, Matrix.one_mul]
    rwa [hg]
  obtain ⟨h, ⟨d, hd, hstab⟩, A, _, hmove⟩ :=
    Sma4D.thm_1_2_homogeneity M (g₀⁻¹.val * p) Sma4D.baseFrame hnd_p'
      (Sma4D.isNondegenPoint_universalForm_baseFrame M)
  refine ⟨M, h * g₀⁻¹, c₀ * d⁻¹, mul_ne_zero hc₀ (inv_ne_zero hd), ?_, fun L hL ↦ ?_⟩
  · have hm : (h * g₀⁻¹).val * p = h.val * (g₀⁻¹.val * p) := by simp [Matrix.mul_assoc]
    rw [hm, hmove]
    ext i j; simp [Sma4D.baseFrame, Sma4D.graphFrame, Matrix.toRows₂, Matrix.mul_apply]
  · have hginv : (h * g₀⁻¹)⁻¹ = g₀ * h⁻¹ := by simp
    have hm : (h * g₀⁻¹)⁻¹.val * L = g₀.val * (h⁻¹.val * L) := by
      rw [hginv]; simp [Matrix.mul_assoc]
    have hL' : Sma4D.IsLagrangian (h⁻¹.val * L) := Sma4D.isLagrangian_mul_sp h⁻¹ hL
    have hstab_inv : Sma4D.universalForm M (h⁻¹.val * L) = d⁻¹ * Sma4D.universalForm M L := by
      have h1 := hstab (h⁻¹.val * L) hL'
      have hh : h.val * (h⁻¹.val * L) = L := by
        have : h.val * h⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel h)
        rw [← Matrix.mul_assoc, this, Matrix.one_mul]
      rw [hh] at h1
      have := congrArg (d⁻¹ * ·) h1.symm
      simpa [← mul_assoc, inv_mul_cancel₀ hd] using this
    rw [hm, hrel₀ (h⁻¹.val * L) hL', hstab_inv, mul_assoc]
    rfl

/-- **Manuscript Theorem 1.2(i)–(ii) & Unconditional GT-integrability:**
(1) Every universal normal form `X_M` is unconditionally formally GT-integrable on `LG(4, 8)`;
(2) `Stab_{Sp(8, K)}(X_M)` acts transitively on `X_M^{nd}`, and hence `Stab_{Sp(8, K)}(X)` acts
    transitively on `X^{nd}` for every GT-integrable SMA hypersurface `X`;
(3) Two universal models `X_M` and `X_{M'}` are `Sp(8, K)`-equivalent if and only if `M` and `M'`
    lie in the same `GL₂(K)`-orbit. -/
theorem thm_1_2_homogeneity_and_invariant {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] :
    (∀ M : BinaryQuartic K, IsGTIntegrable (universalForm M)) ∧
    (∀ M : BinaryQuartic K, IsSpTransitive (universalForm M)) ∧
    (∀ F : Frame4 K → K, IsGTIntegrable F → IsSpTransitive F) ∧
    (∀ M M' : BinaryQuartic K,
      SpEquiv (universalForm M) (universalForm M') ↔ GL2Equiv M M') := by
  refine ⟨fun M ↦ ?_, fun M ↦ ?_, fun F hGT ↦ ?_, fun M M' ↦ ?_⟩
  · rw [isGTIntegrable_eq, universalForm_eq]; exact Sma4D.universalForm_isGTIntegrable M
  · rw [isSpTransitive_eq, universalForm_eq]; exact Sma4D.thm_1_2_homogeneity M
  · rw [isGTIntegrable_eq] at hGT; rw [isSpTransitive_eq]
    exact Sma4D.thm_1_2_homogeneity_of_isGTIntegrable hGT
  · rw [spEquiv_eq, gl2Equiv_eq, universalForm_eq, universalForm_eq]
    exact Sma4D.thm_1_2_orbit_invariant M M'

/-- **Manuscript Theorem 1.2(iii) (Lie-algebra / infinitesimal symmetry dimension):**
For every binary quartic `M`, the Lie-algebra stabilizer `stab_{sp(8, K)}(X_M)` has dimension
`12 + dim_K stab_{gl(2, K)}(M)`, taking the values `16, 14, 13, 13, 12, 12` for Petrov types
`O, N, III, D, II, I` (matching Kruglikov–Morozov). -/
theorem thm_1_2_lie_symmetry_dimension {K : Type*} [Field K] [CharZero K] :
    (∀ M : BinaryQuartic K,
      Module.finrank K (lieStabSp8 (universalForm M)) =
        12 + Module.finrank K (lieStabGL2 M)) ∧
    Module.finrank K (lieStabSp8 (universalForm (repQuartic .O (0 : K)))) = 16 ∧
    Module.finrank K (lieStabSp8 (universalForm (repQuartic .N (0 : K)))) = 14 ∧
    Module.finrank K (lieStabSp8 (universalForm (repQuartic .III (0 : K)))) = 13 ∧
    Module.finrank K (lieStabSp8 (universalForm (repQuartic .D (0 : K)))) = 13 ∧
    Module.finrank K (lieStabSp8 (universalForm (repQuartic .II (0 : K)))) = 12 ∧
    (∀ μ : K, (1 : K) - 9 * μ ^ 2 ≠ 0 →
      Module.finrank K (lieStabSp8 (universalForm (repQuartic .I μ))) = 12) := by
  have hmain : ∀ M : BinaryQuartic K,
      Module.finrank K (lieStabSp8 (universalForm M)) = 12 + Module.finrank K (lieStabGL2 M) :=
    fun M ↦ by
      rw [finrank_lieStabSp8_eq, universalForm_eq]
      exact Sma4D.thm_1_2_lie_symmetry_dimension M
  have hdims := Sma4D.lie_symmetry_dims_by_petrov (K := K) 0 (by norm_num) (by norm_num)
  refine ⟨hmain, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [finrank_lieStabSp8_eq, universalForm_eq]; exact hdims.1
  · rw [finrank_lieStabSp8_eq, universalForm_eq]; exact hdims.2.1
  · rw [finrank_lieStabSp8_eq, universalForm_eq]; exact hdims.2.2.1
  · rw [finrank_lieStabSp8_eq, universalForm_eq]; exact hdims.2.2.2.1
  · rw [finrank_lieStabSp8_eq, universalForm_eq]; exact hdims.2.2.2.2.1
  · intro μ hμ
    have hμ1 : μ ≠ 1 / 3 := fun h ↦ hμ (by rw [h]; ring)
    have hμ2 : μ ≠ -(1 / 3) := fun h ↦ hμ (by rw [h]; ring)
    rw [finrank_lieStabSp8_eq, universalForm_eq]
    exact (Sma4D.lie_symmetry_dims_by_petrov μ hμ1 hμ2).2.2.2.2.2

/-- **Manuscript Theorem 1.3 (Realization / surjectivity of the six Doubrov–Ferapontov types):**
All six Doubrov–Ferapontov equations are unconditionally formally GT-integrable and
`Sp(8, K)`-equivalent to the universal normal forms of their respective Petrov types
`O, N, III, D, II, I` (with every type-`I` modulus `μ`, `1 - 9 μ² ≠ 0`, realized by
`dfGeneralHeavenly (1 - 3 μ) (1 + 3 μ)`). -/
theorem thm_1_3_six_df_realization {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] :
    IsGTIntegrable (dfWave (K := K)) ∧
    IsGTIntegrable (dfSecondHeavenly (K := K)) ∧
    IsGTIntegrable (dfModifiedHeavenly (K := K)) ∧
    IsGTIntegrable (dfFirstHeavenly (K := K)) ∧
    IsGTIntegrable (dfHusain (K := K)) ∧
    (∀ α β : K, α ≠ 0 → β ≠ 0 → α + β ≠ 0 → IsGTIntegrable (dfGeneralHeavenly α β)) ∧
    SpEquiv (dfWave (K := K)) (universalForm (repQuartic .O 0)) ∧
    SpEquiv (dfSecondHeavenly (K := K)) (universalForm (repQuartic .N 0)) ∧
    SpEquiv (dfModifiedHeavenly (K := K)) (universalForm (repQuartic .III 0)) ∧
    SpEquiv (dfFirstHeavenly (K := K)) (universalForm (repQuartic .D 0)) ∧
    SpEquiv (dfHusain (K := K)) (universalForm (repQuartic .II 0)) ∧
    (∀ μ : K, (1 : K) - 9 * μ ^ 2 ≠ 0 →
      SpEquiv (dfGeneralHeavenly (1 - 3 * μ) (1 + 3 * μ)) (universalForm (repQuartic .I μ))) :=
  Sma4D.thm_1_3_six_df_realization

/-- **Manuscript Theorem 1.3 (Classification, pairwise inequivalence, and `S₃` cross-ratio modulus):**
(1) Every formally GT-integrable 4D SMA hypersurface is `Sp(8, K)`-equivalent to one of the six
    Doubrov–Ferapontov normal forms;
(2) The six Doubrov–Ferapontov families are pairwise `Sp(8, K)`-inequivalent;
(3) Two general heavenly equations are `Sp(8, K)`-equivalent if and only if their parameter triples
    `(α, β, -(α + β))` agree up to a nonzero scalar and a permutation in `S₃`. -/
theorem thm_1_3_six_df_classification {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] :
    (∀ F : Frame4 K → K, IsGTIntegrable F →
      SpEquiv F dfWave ∨
      SpEquiv F dfSecondHeavenly ∨
      SpEquiv F dfModifiedHeavenly ∨
      SpEquiv F dfFirstHeavenly ∨
      SpEquiv F dfHusain ∨
      ∃ α β : K, α ≠ 0 ∧ β ≠ 0 ∧ α + β ≠ 0 ∧ SpEquiv F (dfGeneralHeavenly α β)) ∧
    (¬ SpEquiv (dfWave (K := K)) dfSecondHeavenly ∧
     ¬ SpEquiv (dfWave (K := K)) dfModifiedHeavenly ∧
     ¬ SpEquiv (dfWave (K := K)) dfFirstHeavenly ∧
     ¬ SpEquiv (dfWave (K := K)) dfHusain ∧
     (∀ α β : K, α ≠ 0 → β ≠ 0 → α + β ≠ 0 → ¬ SpEquiv dfWave (dfGeneralHeavenly α β)) ∧
     ¬ SpEquiv (dfSecondHeavenly (K := K)) dfModifiedHeavenly ∧
     ¬ SpEquiv (dfSecondHeavenly (K := K)) dfFirstHeavenly ∧
     ¬ SpEquiv (dfSecondHeavenly (K := K)) dfHusain ∧
     (∀ α β : K, α ≠ 0 → β ≠ 0 → α + β ≠ 0 → ¬ SpEquiv dfSecondHeavenly (dfGeneralHeavenly α β)) ∧
     ¬ SpEquiv (dfModifiedHeavenly (K := K)) dfFirstHeavenly ∧
     ¬ SpEquiv (dfModifiedHeavenly (K := K)) dfHusain ∧
     (∀ α β : K, α ≠ 0 → β ≠ 0 → α + β ≠ 0 → ¬ SpEquiv dfModifiedHeavenly (dfGeneralHeavenly α β)) ∧
     ¬ SpEquiv (dfFirstHeavenly (K := K)) dfHusain ∧
     (∀ α β : K, α ≠ 0 → β ≠ 0 → α + β ≠ 0 → ¬ SpEquiv dfFirstHeavenly (dfGeneralHeavenly α β)) ∧
     (∀ α β : K, α ≠ 0 → β ≠ 0 → α + β ≠ 0 → ¬ SpEquiv dfHusain (dfGeneralHeavenly α β))) ∧
    (∀ α₁ β₁ α₂ β₂ : K, α₁ ≠ 0 → β₁ ≠ 0 → α₁ + β₁ ≠ 0 →
      α₂ ≠ 0 → β₂ ≠ 0 → α₂ + β₂ ≠ 0 →
      (SpEquiv (dfGeneralHeavenly α₁ β₁) (dfGeneralHeavenly α₂ β₂) ↔
        ParamPermEquiv α₁ β₁ α₂ β₂)) :=
  Sma4D.thm_1_3_six_df_classification

/-- **Manuscript Proposition 8.2 (Explicit `sp(8, K)` cone symmetries `Z_κ · F_M = 0`):**
For every binary quartic `M` and every symmetric `2 × 2` matrix `κ`, the explicit Lie algebra
element `Z_κ = coneSymmetry M κ hκ ∈ sp(8, K)` annihilates `universalForm M` identically on
symmetric `4 × 4` matrices. -/
theorem prop_8_2_explicit_cone_symmetries {K : Type*} [Field K] [CharZero K]
    (M : BinaryQuartic K) (κ : Mat2 K) (hκ : κ.IsSymm) :
    ∀ U : Mat4 K, U.IsSymm → sp8LieAct (coneSymmetry M κ hκ) (universalForm M) U = 0 :=
  Sma4D.prop_8_2_explicit_cone_symmetries M κ hκ

end Sma4DChallenge
