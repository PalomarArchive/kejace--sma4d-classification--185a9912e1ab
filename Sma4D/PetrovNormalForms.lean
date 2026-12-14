module

public import Sma4D.Defs
public import Sma4D.BinaryQuartics
public import Sma4D.DFTransitivityA
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Sma4D.SpinorCalculus
import Sma4D.SymplecticCharts
import Sma4D.GTInvariance
import Sma4D.Prolongation
import Sma4D.Symmetries
import Sma4D.DFTransitivityB
import Sma4D.DFTransitivityC

/-!
# The six Doubrov–Ferapontov normal forms, homogeneity, and the Petrov bijection

Proves:
- Explicit `Sp(8, K)`-equivalences between all six Doubrov–Ferapontov equations and the
  universal normal forms `F_M` (`spEquiv_dfWave_universalForm`,
  `spEquiv_dfSecondHeavenly_universalForm`, `spEquiv_dfModifiedHeavenly_universalForm`,
  `spEquiv_dfFirstHeavenly_universalForm`, `spEquiv_dfHusain_universalForm`,
  `spEquiv_dfGeneralHeavenly_universalForm`),
- **Theorem 1.2(i)** (`thm_1_2_homogeneity`): `Stab_{Sp(8, K)}(X_M)` acts transitively on
  the nondegenerate locus `X_M^{nd}` for every binary quartic `M`,
- **Unconditional GT-integrability** (`universalForm_isGTIntegrable`): every `X_M` is
  formally GT-integrable on `LG(4, 8)` without external `[DF10]` input,
- **Theorem 1.2(ii)** (`thm_1_2_orbit_invariant`): `SpEquiv (universalForm M) (universalForm M') ↔ GL2Equiv M M'`,
- **Theorem 1.3** (`thm_1_3_six_df_realization`, `thm_1_3_six_df_classification`): realization,
  exhaustiveness, pairwise `Sp(8, K)`-inequivalence, and exact `S₃` cross-ratio modulus of the
  six Doubrov–Ferapontov normal forms.
-/

@[expose] public section

namespace Sma4D

open Matrix
open scoped BigOperators

section QuadraticShearCriterion

variable {K : Type*} [Field K] [CharZero K]

/-- Eleven constant `{0, 1}` symmetric test matrices (ten rank-3 matrices plus `I₄`) that
uniquely detect the cubic `(C * U.adjugate).trace` and quartic `c₄ * U.det` parts. -/
private def test11 : List (Mat4 K) :=
  [!![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
   !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
   !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1],
   !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0],
   !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
   !![1, 0, 1, 0; 0, 1, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1],
   !![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 1],
   !![1, 0, 0, 0; 0, 1, 1, 0; 0, 1, 1, 0; 0, 0, 0, 1],
   !![1, 0, 0, 0; 0, 1, 0, 1; 0, 0, 1, 0; 0, 1, 0, 1],
   !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 1; 0, 0, 1, 1],
   !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]]

omit [CharZero K] in
private theorem test11_isSymm : ∀ U ∈ (test11 : List (Mat4 K)), U.IsSymm := by
  intro U hU
  simp only [test11, List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp)

private theorem cubic_quartic_zero_of_test11 {C : Mat4 K} (hC : C.IsSymm) {c₄ : K}
    (h : ∀ U ∈ (test11 : List (Mat4 K)), (C * U.adjugate).trace + c₄ * U.det = 0) :
    C = 0 ∧ c₄ = 0 := by
  have h10 : C 1 0 = C 0 1 := congrFun (congrFun hC 0) 1
  have h20 : C 2 0 = C 0 2 := congrFun (congrFun hC 0) 2
  have h30 : C 3 0 = C 0 3 := congrFun (congrFun hC 0) 3
  have h21 : C 2 1 = C 1 2 := congrFun (congrFun hC 1) 2
  have h31 : C 3 1 = C 1 3 := congrFun (congrFun hC 1) 3
  have h32 : C 3 2 = C 2 3 := congrFun (congrFun hC 2) 3
  have ev : ∀ U ∈ (test11 : List (Mat4 K)), (C * adj4 U).trace + c₄ * U.det = 0 := by
    intro U hU
    rw [← adjugate_eq_adj4 (test11_isSymm U hU)]
    exact h U hU
  simp only [test11, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ev
  rcases ev with ⟨e0, e1, e2, e3, e01, e02, e03, e12, e13, e23, eid⟩
  simp only [adj4, det_fin_four, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, h10, h20, h30, h21, h31, h32] at e0 e1 e2 e3 e01 e02 e03 e12 e13 e23 eid
  have c00 : C 0 0 = 0 := by linear_combination e0
  have c11 : C 1 1 = 0 := by linear_combination e1
  have c22 : C 2 2 = 0 := by linear_combination e2
  have c33 : C 3 3 = 0 := by linear_combination e3
  have c01 : C 0 1 = 0 := by linear_combination -(e01 - c00 - c11) / 2
  have c02 : C 0 2 = 0 := by linear_combination -(e02 - c00 - c22) / 2
  have c03 : C 0 3 = 0 := by linear_combination -(e03 - c00 - c33) / 2
  have c12 : C 1 2 = 0 := by linear_combination -(e12 - c11 - c22) / 2
  have c13 : C 1 3 = 0 := by linear_combination -(e13 - c11 - c33) / 2
  have c23 : C 2 3 = 0 := by linear_combination -(e23 - c22 - c33) / 2
  have hc4 : c₄ = 0 := by linear_combination eid - c00 - c11 - c22 - c33
  refine ⟨?_, hc4⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [c00, c11, c22, c33, c01, c02, c03, c12, c13, c23, h10, h20, h30, h21, h31, h32]

/-- **11-matrix shear normalization criterion:** if a Plücker form `F_mid` has purely quadratic
affine restriction `tr(G₀ U) + W_M(U) + R_{-S₀}(U)` and its pullback by `gShear S₀` agrees with
`universalAffine M` on the 11 constant matrices `test11`, then `spPullback (gShear S₀) F_mid`
coincides with `universalForm M` on all of `LG(4, 8)`. -/
private theorem spPullback_gShear_eq_universalForm {F_mid : Frame4 K → K}
    (hF : IsPluckerForm F_mid) {S₀ : Mat4 K} (hS₀ : S₀.IsSymm) (M : BinaryQuartic K)
    (hquad : ∀ U : Mat4 K, U.IsSymm →
      F_mid (graphFrame U) = (G0 * U).trace + halfWeylForm M U + ricciForm (-S₀) U)
    (htest : ∀ U ∈ (test11 : List (Mat4 K)),
      F_mid ((gShear S₀ hS₀).val * graphFrame U) = universalAffine M U) :
    ∀ L : Frame4 K, IsLagrangian L →
      spPullback (gShear S₀ hS₀) F_mid L = universalForm M L := by
  let F' : Frame4 K → K := spPullback (gShear S₀ hS₀) F_mid
  have hF'pl : IsPluckerForm F' := hF.pullback _
  have hF0 : F_mid baseFrame = 0 := by
    have := hquad 0 isSymm_zero
    simpa [baseFrame, halfWeylForm, ricciForm] using this
  have hdec_mid : ∀ U : Mat4 K, U.IsSymm →
      F_mid (graphFrame U) = 0 + (G0 * U).trace + halfWeylForm M U + oppHalfWeylForm 0 U +
        ricciForm (-S₀) U + ((0 : Mat4 K) * U.adjugate).trace + 0 * U.det := fun U hU ↦ by
    rw [hquad U hU]; simp [oppHalfWeylForm, halfWeylForm]
  have hmid_jets := affine_decomp_derivs G0_isSymm hdec_mid
  have hsh := shear_jets hF hF0 hS₀
  obtain ⟨c₀, c₄, G₁, S₁, C₁, M₁, A₁, hG₁, hS₁, hC₁, hdec'⟩ := hF'pl.affine_decomp
  have hF'_jets := affine_decomp_derivs hG₁ hdec'
  have hc₀ : c₀ = 0 := by rw [← hF'_jets.1]; exact hsh.1
  have hG_eq : G₁ = G0 := by
    rw [← hF'_jets.2.2.1, hsh.2.2.1, hmid_jets.2.2.1]
  have h2eq : ∀ H : Mat4 K, H.IsSymm →
      halfWeylForm (M₁ - M) H + oppHalfWeylForm A₁ H + ricciForm S₁ H = 0 := by
    intro H hH
    have h1 := hF'_jets.2.2.2.1 H hH
    have h2 := hsh.2.2.2.1 H hH
    have h3 := hmid_jets.2.2.2.1 H hH
    rw [hmid_jets.2.2.1] at h2
    have hric : ricciForm (-S₀) H + ((S₀ * H).trace * (G0 * H).trace - (G0 * H * S₀ * H).trace) = 0 := by
      simp only [ricciForm, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg]
      ring
    have hhw : halfWeylForm (M₁ - M) H = halfWeylForm M₁ H - halfWeylForm M H := by
      simp only [halfWeylForm, Pi.sub_apply]; ring
    have hopp0 : oppHalfWeylForm (0 : BinaryQuartic K) H = 0 := by
      simp [oppHalfWeylForm, halfWeylForm]
    rw [hhw]
    have h2' : 2 * (halfWeylForm M₁ H + oppHalfWeylForm A₁ H + ricciForm S₁ H) =
        2 * halfWeylForm M H := by
      rw [← h1, h2, h3, hopp0, add_zero]
      linear_combination 2 * hric
    have : 2 * (halfWeylForm M₁ H - halfWeylForm M H + oppHalfWeylForm A₁ H + ricciForm S₁ H) = 0 := by
      linear_combination h2'
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  obtain ⟨hMdiff, hA₁, hS₁0⟩ := quad_decomp_unique hS₁ h2eq
  have hM₁ : M₁ = M := sub_eq_zero.mp hMdiff
  let ΔC : Mat4 K := C₁ + (invI M / 4) • G0
  have hΔC : ΔC.IsSymm := hC₁.add (G0_isSymm.smul _)
  let Δc₄ : K := c₄ + invJ M
  have hdiff : ∀ U : Mat4 K, U.IsSymm →
      F' (graphFrame U) - universalAffine M U = (ΔC * U.adjugate).trace + Δc₄ * U.det := by
    intro U hU
    rw [hdec' U hU, hc₀, hG_eq, hM₁, hA₁, hS₁0]
    simp only [universalAffine, e3G0, oppHalfWeylForm, halfWeylForm, ricciForm, ΔC, Δc₄,
      Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_zero, zero_mul, mul_zero, zero_add, Pi.zero_apply]
    ring
  have h11 : ∀ U ∈ (test11 : List (Mat4 K)), (ΔC * U.adjugate).trace + Δc₄ * U.det = 0 := by
    intro U hU
    rw [← hdiff U (test11_isSymm U hU)]
    exact sub_eq_zero.mpr (htest U hU)
  obtain ⟨hΔC0, hΔc₄0⟩ := cubic_quartic_zero_of_test11 hΔC h11
  refine IsPluckerForm.eq_on_lagrangian_of_eq_on_symm hF'pl (isPluckerForm_universalForm M) ?_
  intro U hU
  rw [universalForm_graphFrame M hU]
  have hd := hdiff U hU
  rw [hΔC0, hΔc₄0, Matrix.zero_mul, Matrix.trace_zero, zero_mul, add_zero] at hd
  exact sub_eq_zero.mp hd

omit [CharZero K] in
/-- Helper evaluating `(gTranslate P * gCongr A).val * graphFrame U` via `df*` on `P + A⁻¹ᵀ U A⁻¹`. -/
private theorem spPullback_translate_congr_graphFrame {F : Frame4 K → K} (hF : IsPluckerForm F)
    {P A : Mat4 K} (hP : P.IsSymm) (hA : IsUnit A.det) (U : Mat4 K) :
    F ((gTranslate P hP * gCongr A hA).val * graphFrame U) =
      A.det * F (graphFrame (P + A⁻¹.transpose * U * A⁻¹)) := by
  have h1 : (gTranslate P hP * gCongr A hA).val * graphFrame U =
      (gTranslate P hP).val * ((gCongr A hA).val * graphFrame U) := by
    simp [Matrix.mul_assoc]
  rw [h1]
  have h2 : spPullback (gCongr A hA) (spPullback (gTranslate P hP) F) (graphFrame U) =
      A.det * spPullback (gTranslate P hP) F (graphFrame (A⁻¹.transpose * U * A⁻¹)) :=
    spPullback_gCongr_graphFrame (hF.pullback _) A hA U
  simpa [spPullback, gTranslate_mul_graphFrame, add_comm] using h2

omit [CharZero K] in
/-- Helper evaluating `(gTranslate P * gCongr A).val * ((gShear S).val * graphFrame U)` using
precomputed sparse matrices `C₁ = A * S`, `D₀ = P * A`, `D₁ = P * C₁ + B`. -/
private theorem translate_congr_shear_graphFrame {P A B S C₁ D₀ D₁ U : Mat4 K}
    (hP : P.IsSymm) (hA : IsUnit A.det) (hS : S.IsSymm) (hB : A⁻¹.transpose = B)
    (hC₁ : A * S = C₁) (hD₀ : P * A = D₀) (hD₁ : P * C₁ + B = D₁) :
    (gTranslate P hP * gCongr A hA).val * ((gShear S hS).val * graphFrame U) =
      Matrix.fromRows (A + C₁ * U) (D₀ + D₁ * U) := by
  rw [gShear_mul_graphFrame]
  have hm : (gTranslate P hP * gCongr A hA).val * Matrix.fromRows (1 + S * U) U =
      (gTranslate P hP).val * ((gCongr A hA).val * Matrix.fromRows (1 + S * U) U) := by
    simp [Matrix.mul_assoc]
  rw [hm]
  change Matrix.fromBlocks 1 0 P 1 * (Matrix.fromBlocks A 0 0 A⁻¹.transpose * Matrix.fromRows (1 + S * U) U) = _
  rw [fromBlocks_mul_fromRows, fromBlocks_mul_fromRows, hB]
  congr 1
  · simp [mul_add, ← Matrix.mul_assoc, hC₁]
  · simp [mul_add, add_mul, ← Matrix.mul_assoc, hC₁, hD₀, ← hD₁, add_assoc]

omit [CharZero K] in
private lemma trace_G0_mul (M : Mat4 K) :
    (G0 * M).trace = M 3 0 - M 2 1 - M 1 2 + M 0 3 := by
  simp [G0, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]; ring

omit [CharZero K] in
private lemma frameMinor_0123_fromRows (X Y : Mat4 K) :
    frameMinor ![0, 1, 2, 3] (Matrix.fromRows X Y) = X.det := by
  simp only [frameMinor]; congr 1; ext i j; fin_cases i <;> simp [rowIdx]

omit [CharZero K] in
private lemma frameMinor_0143_fromRows (X Y : Mat4 K) :
    frameMinor ![0, 1, 4, 3] (Matrix.fromRows X Y) = (Matrix.of ![X 0, X 1, Y 0, X 3]).det := by
  simp only [frameMinor]; congr 1; ext i j; fin_cases i <;> simp [rowIdx]

omit [CharZero K] in
private lemma frameMinor_0427_fromRows (X Y : Mat4 K) :
    frameMinor ![0, 4, 2, 7] (Matrix.fromRows X Y) = (Matrix.of ![X 0, Y 0, X 2, Y 3]).det := by
  simp only [frameMinor]; congr 1; ext i j; fin_cases i <;> simp [rowIdx]

omit [CharZero K] in
private lemma frameMinor_0145_fromRows (X Y : Mat4 K) :
    frameMinor ![0, 1, 4, 5] (Matrix.fromRows X Y) = (Matrix.of ![X 0, X 1, Y 0, Y 1]).det := by
  simp only [frameMinor]; congr 1; ext i j; fin_cases i <;> simp [rowIdx]

omit [CharZero K] in
private lemma frameMinor_4123_fromRows (X Y : Mat4 K) :
    frameMinor ![4, 1, 2, 3] (Matrix.fromRows X Y) = (Matrix.of ![Y 0, X 1, X 2, X 3]).det := by
  simp only [frameMinor]; congr 1; ext i j; fin_cases i <;> simp [rowIdx]

omit [CharZero K] in
private lemma frameMinor_0523_fromRows (X Y : Mat4 K) :
    frameMinor ![0, 5, 2, 3] (Matrix.fromRows X Y) = (Matrix.of ![X 0, Y 1, X 2, X 3]).det := by
  simp only [frameMinor]; congr 1; ext i j; fin_cases i <;> simp [rowIdx]

omit [CharZero K] in
private lemma frameMinor_0426_fromRows (X Y : Mat4 K) :
    frameMinor ![0, 4, 2, 6] (Matrix.fromRows X Y) = (Matrix.of ![X 0, Y 0, X 2, Y 2]).det := by
  simp only [frameMinor]; congr 1; ext i j; fin_cases i <;> simp [rowIdx]

end QuadraticShearCriterion

section SixDFEquivalences

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- **1. Linear wave (Petrov type `O`):** `SpEquiv dfWave (universalForm (repQuartic .O 0))`. -/
theorem spEquiv_dfWave_universalForm :
    SpEquiv (dfWave (K := K)) (universalForm (repQuartic .O 0)) := by
  obtain ⟨iK, hiK⟩ := exists_sq_eq (-1 : K)
  have hi0 : iK ≠ 0 := fun h ↦ by
    have : (-1 : K) = 0 := by rw [← hiK, h]; ring
    norm_num at this
  let A : Mat4 K := !![1 / 2, 0, 0, 1 / 2; 0, 1 / 2, 1 / 2, 0;
                       0, -(iK / 2), iK / 2, 0; 1 / 2, 0, 0, -(1 / 2)]
  let B : Mat4 K := !![1, 0, 0, 1; 0, 1, 1, 0; 0, iK, -iK, 0; 1, 0, 0, -1]
  have hAdet : A.det = -(iK / 4) := by
    rw [det_fin_four]; simp [A]; ring
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (by rw [hAdet]; intro h; apply hi0; linear_combination -4 * h)
  have hinv : A⁻¹ = B.transpose := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_four]
    all_goals first | ring1 | linear_combination -hiK
  have hAB : A⁻¹.transpose = B := by rw [hinv, Matrix.transpose_transpose]
  refine ⟨gCongr A hA, 2 * A.det, mul_ne_zero two_ne_zero hA.ne_zero, ?_⟩
  refine IsPluckerForm.eq_on_lagrangian_of_eq_on_symm
    (isPluckerForm_dfWave.pullback _) ((isPluckerForm_universalForm _).smul _) ?_
  intro U hU
  have h01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
  have h02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
  have h03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
  have h12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
  have h13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
  have h23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
  have hpull := spPullback_gCongr_graphFrame isPluckerForm_dfWave A hA U
  change dfWave ((gCongr A hA).val * graphFrame U) = (2 * A.det) * universalForm (repQuartic .O 0) (graphFrame U)
  rw [show dfWave ((gCongr A hA).val * graphFrame U) = spPullback (gCongr A hA) dfWave (graphFrame U) from rfl,
    hpull, hAB, hinv, universalForm_graphFrame _ hU]
  have hdf : ∀ V : Mat4 K, dfWave (graphFrame V) = V 0 0 - V 1 1 - V 2 2 - V 3 3 := fun V ↦ by
    simp [dfWave, frameMinor, graphFrame, det_fin_four, rowIdx]
  rw [hdf]
  simp only [universalAffine, repQuartic, halfWeylForm, invI, invJ, e3G0, G0_trace_mul_symm hU,
    B, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
    h01, h02, h03, h12, h13, h23]
  linear_combination -A.det * (U 1 1 - 2 * U 1 2 + U 2 2) * hiK

omit [IsAlgClosed K] in
/-- **2. Second heavenly (Petrov type `N`):** `SpEquiv dfSecondHeavenly (universalForm (repQuartic .N 0))`. -/
theorem spEquiv_dfSecondHeavenly_universalForm :
    SpEquiv (dfSecondHeavenly (K := K)) (universalForm (repQuartic .N 0)) := by
  let A : Mat4 K := !![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1 / 2; 0, -(1 / 2), 0, 0]
  let B : Mat4 K := !![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 2; 0, -2, 0, 0]
  have hAdet : A.det = -(1 / 4 : K) := by rw [det_fin_four]; simp [A]; ring
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (by rw [hAdet]; norm_num)
  have hinv : A⁻¹ = B.transpose := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_four]
  have hAB : A⁻¹.transpose = B := by rw [hinv, Matrix.transpose_transpose]
  refine ⟨gCongr A hA, -(1 / 4 : K), by norm_num, ?_⟩
  refine IsPluckerForm.eq_on_lagrangian_of_eq_on_symm
    (isPluckerForm_dfSecondHeavenly.pullback _) ((isPluckerForm_universalForm _).smul _) ?_
  intro U hU
  have h01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
  have h02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
  have h03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
  have h12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
  have h13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
  have h23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
  have hpull := spPullback_gCongr_graphFrame isPluckerForm_dfSecondHeavenly A hA U
  change dfSecondHeavenly ((gCongr A hA).val * graphFrame U) =
    -(1 / 4 : K) * universalForm (repQuartic .N 0) (graphFrame U)
  rw [show dfSecondHeavenly ((gCongr A hA).val * graphFrame U) =
      spPullback (gCongr A hA) dfSecondHeavenly (graphFrame U) from rfl,
    hpull, hAdet, hAB, hinv, universalForm_graphFrame _ hU]
  have hdf : ∀ V : Mat4 K, dfSecondHeavenly (graphFrame V) =
      V 0 2 + V 1 3 + V 0 0 * V 1 1 - V 0 1 * V 1 0 := fun V ↦ by
    simp [dfSecondHeavenly, frameMinor, graphFrame, det_fin_four, rowIdx]; ring
  rw [hdf]
  simp only [universalAffine, repQuartic, halfWeylForm, invI, invJ, e3G0, G0_trace_mul_symm hU,
    B, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
    h01, h02, h03, h12, h13, h23]
  ring

private def dfModP : Mat4 K := !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]
private def dfModA : Mat4 K := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1 / 2; 0, 0, -(1 / 2), 0]
private def dfModB : Mat4 K := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 2; 0, 0, -2, 0]
private def dfModS : Mat4 K := !![0, 0, 1, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0]
private def dfModM : BinaryQuartic K := ![0, -1, 0, 0, 0]
private def dfModC₁ : Mat4 K := !![0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0; -(1 / 2), 0, 0, 0]
private def dfModD₀ : Mat4 K := !![0, 0, -(1 / 2), 0; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]
private def dfModD₁ : Mat4 K := !![1 / 2, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 2; 0, 0, -1, 0]

omit [IsAlgClosed K] in
private lemma dfMod_htest :
    ∀ U ∈ (test11 : List (Mat4 K)),
      (4 : K) * dfModifiedHeavenly (Matrix.fromRows (dfModA + dfModC₁ * U) (dfModD₀ + dfModD₁ * U)) =
        universalAffine dfModM U := by
  intro U hU
  rw [universalAffine, e3G0, adjugate_eq_adj4 (test11_isSymm U hU), trace_G0_mul, trace_G0_mul]
  simp only [test11, List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [dfModifiedHeavenly, frameMinor_0143_fromRows, frameMinor_0427_fromRows,
      halfWeylForm, invI, invJ, adj4, det_fin_four, dfModA, dfModC₁, dfModD₀, dfModD₁, dfModM,
      Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_zero]
    norm_num

omit [IsAlgClosed K] in
/-- **3. Modified heavenly (Petrov type `III`):** `SpEquiv dfModifiedHeavenly (universalForm (repQuartic .III 0))`. -/
theorem spEquiv_dfModifiedHeavenly_universalForm :
    SpEquiv (dfModifiedHeavenly (K := K)) (universalForm (repQuartic .III 0)) := by
  have hP : (dfModP : Mat4 K).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [dfModP]
  have hAdet : (dfModA : Mat4 K).det = 1 / 4 := by rw [det_fin_four]; simp [dfModA]; ring
  have hA : IsUnit (dfModA : Mat4 K).det := isUnit_iff_ne_zero.mpr (by rw [hAdet]; norm_num)
  have hinv : (dfModA : Mat4 K)⁻¹ = dfModB.transpose := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [dfModA, dfModB, Matrix.mul_apply, Fin.sum_univ_four]
  have hAB : (dfModA : Mat4 K)⁻¹.transpose = dfModB := by rw [hinv, Matrix.transpose_transpose]
  have hS : (dfModS : Mat4 K).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [dfModS]
  have hC₁ : (dfModA : Mat4 K) * dfModS = dfModC₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dfModA, dfModS, dfModC₁, Matrix.mul_apply, Fin.sum_univ_four]
  have hD₀ : (dfModP : Mat4 K) * dfModA = dfModD₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dfModP, dfModA, dfModD₀, Matrix.mul_apply, Fin.sum_univ_four]
  have hD₁ : (dfModP : Mat4 K) * dfModC₁ + dfModB = dfModD₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dfModP, dfModC₁, dfModB, dfModD₁]
    all_goals norm_num
  let g₁ := gTranslate (dfModP : Mat4 K) hP * gCongr dfModA hA
  let F_mid : Frame4 K → K := fun L ↦ 4 * dfModifiedHeavenly (g₁.val * L)
  have hF_mid : IsPluckerForm F_mid := (isPluckerForm_dfModifiedHeavenly.pullback g₁).smul 4
  have hquad : ∀ U : Mat4 K, U.IsSymm →
      F_mid (graphFrame U) = (G0 * U).trace + halfWeylForm dfModM U + ricciForm (-dfModS) U := by
    intro U hU
    have h01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
    have h02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
    have h03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
    have h12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    have h13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
    have h23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
    dsimp only [F_mid, g₁]
    rw [spPullback_translate_congr_graphFrame isPluckerForm_dfModifiedHeavenly hP hA U, hAdet, hAB, hinv]
    have hdf : ∀ V : Mat4 K, dfModifiedHeavenly (graphFrame V) =
        V 0 2 - (V 0 1 * V 3 3 - V 0 3 * V 3 1) := fun V ↦ by
      simp [dfModifiedHeavenly, frameMinor, graphFrame, det_fin_four, rowIdx]; ring
    rw [hdf]
    simp only [halfWeylForm, ricciForm, dfModM, dfModP, dfModB, dfModS, G0,
      Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      h01, h02, h03, h12, h13, h23]
    ring
  have htest : ∀ U ∈ (test11 : List (Mat4 K)),
      F_mid ((gShear dfModS hS).val * graphFrame U) = universalAffine dfModM U := fun U hU ↦ by
    dsimp only [F_mid, g₁]
    rw [translate_congr_shear_graphFrame hP hA hS hAB hC₁ hD₀ hD₁]
    exact dfMod_htest U hU
  have hsh := spPullback_gShear_eq_universalForm hF_mid hS dfModM hquad htest
  have hEqM : SpEquiv (dfModifiedHeavenly (K := K)) (universalForm dfModM) := by
    refine ⟨g₁ * gShear dfModS hS, 1 / 4, by norm_num, fun L hL ↦ ?_⟩
    have h1 := hsh L hL
    have hmul : (g₁ * gShear dfModS hS).val * L = g₁.val * ((gShear dfModS hS).val * L) := by
      simp [Matrix.mul_assoc]
    rw [hmul]
    change (4 : K) * dfModifiedHeavenly (g₁.val * ((gShear dfModS hS).val * L)) = universalForm dfModM L at h1
    linear_combination (1 / 4 : K) * h1
  exact hEqM.trans (spEquiv_universalForm_of_gl2Equiv gl2Equiv_dfMod)

private def df1P : Mat4 K := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
private def df1A : Mat4 K := !![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1 / 2; 0, -(1 / 2), 0, 0]
private def df1B : Mat4 K := !![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 2; 0, -2, 0, 0]
private def df1S : Mat4 K := -(1 / 3 : K) • G0
private def df1M : BinaryQuartic K := ![0, 0, 2 / 3, 0, 0]
private def df1C₁ : Mat4 K := !![0, 0, 0, -(1 / 3); 0, 1 / 3, 0, 0; -(1 / 6), 0, 0, 0; 0, 0, -(1 / 6), 0]
private def df1D₀ : Mat4 K := !![0, 0, 0, 1 / 2; 0, -(1 / 2), 0, 0; 1, 0, 0, 0; 0, 0, 1, 0]
private def df1D₁ : Mat4 K := !![5 / 6, 0, 0, 0; 0, 0, 5 / 6, 0; 0, 0, 0, 5 / 3; 0, -(5 / 3), 0, 0]

omit [IsAlgClosed K] in
private lemma df1_htest :
    ∀ U ∈ (test11 : List (Mat4 K)),
      (-4 : K) * dfFirstHeavenly (Matrix.fromRows (df1A + df1C₁ * U) (df1D₀ + df1D₁ * U)) =
        universalAffine df1M U := by
  intro U hU
  rw [universalAffine, e3G0, adjugate_eq_adj4 (test11_isSymm U hU), trace_G0_mul, trace_G0_mul]
  simp only [test11, List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [dfFirstHeavenly, frameMinor_0145_fromRows, frameMinor_0123_fromRows,
      halfWeylForm, invI, invJ, adj4, det_fin_four, df1A, df1C₁, df1D₀, df1D₁, df1M,
      Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_zero]
    norm_num

/-- **4. First heavenly (Petrov type `D`):** `SpEquiv dfFirstHeavenly (universalForm (repQuartic .D 0))`. -/
theorem spEquiv_dfFirstHeavenly_universalForm :
    SpEquiv (dfFirstHeavenly (K := K)) (universalForm (repQuartic .D 0)) := by
  have hP : (df1P : Mat4 K).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [df1P]
  have hAdet : (df1A : Mat4 K).det = -(1 / 4 : K) := by rw [det_fin_four]; simp [df1A]; ring
  have hA : IsUnit (df1A : Mat4 K).det := isUnit_iff_ne_zero.mpr (by rw [hAdet]; norm_num)
  have hinv : (df1A : Mat4 K)⁻¹ = df1B.transpose := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [df1A, df1B, Matrix.mul_apply, Fin.sum_univ_four]
  have hAB : (df1A : Mat4 K)⁻¹.transpose = df1B := by rw [hinv, Matrix.transpose_transpose]
  have hS : (df1S : Mat4 K).IsSymm := G0_isSymm.smul _
  have hC₁ : (df1A : Mat4 K) * df1S = df1C₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [df1A, df1S, G0, df1C₁, Matrix.mul_apply, Fin.sum_univ_four]
    all_goals norm_num
  have hD₀ : (df1P : Mat4 K) * df1A = df1D₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [df1P, df1A, df1D₀, Matrix.mul_apply, Fin.sum_univ_four]
  have hD₁ : (df1P : Mat4 K) * df1C₁ + df1B = df1D₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [df1P, df1C₁, df1B, df1D₁]
    all_goals norm_num
  let g₁ := gTranslate (df1P : Mat4 K) hP * gCongr df1A hA
  let F_mid : Frame4 K → K := fun L ↦ -4 * dfFirstHeavenly (g₁.val * L)
  have hF_mid : IsPluckerForm F_mid := (isPluckerForm_dfFirstHeavenly.pullback g₁).smul (-4)
  have hquad : ∀ U : Mat4 K, U.IsSymm →
      F_mid (graphFrame U) = (G0 * U).trace + halfWeylForm df1M U + ricciForm (-df1S) U := by
    intro U hU
    have h01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
    have h02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
    have h03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
    have h12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    have h13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
    have h23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
    dsimp only [F_mid, g₁]
    rw [spPullback_translate_congr_graphFrame isPluckerForm_dfFirstHeavenly hP hA U, hAdet, hAB, hinv]
    have hdf : ∀ V : Mat4 K, dfFirstHeavenly (graphFrame V) =
        V 0 2 * V 1 3 - V 0 3 * V 1 2 - 1 := fun V ↦ by
      simp [dfFirstHeavenly, frameMinor, graphFrame, det_fin_four, rowIdx]
    rw [hdf]
    simp only [halfWeylForm, ricciForm, df1M, df1P, df1B, df1S, G0,
      Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      h01, h02, h03, h12, h13, h23]
    ring
  have htest : ∀ U ∈ (test11 : List (Mat4 K)),
      F_mid ((gShear df1S hS).val * graphFrame U) = universalAffine df1M U := fun U hU ↦ by
    dsimp only [F_mid, g₁]
    rw [translate_congr_shear_graphFrame hP hA hS hAB hC₁ hD₀ hD₁]
    exact df1_htest U hU
  have hsh := spPullback_gShear_eq_universalForm hF_mid hS df1M hquad htest
  have hEqM : SpEquiv (dfFirstHeavenly (K := K)) (universalForm df1M) := by
    refine ⟨g₁ * gShear df1S hS, -(1 / 4 : K), by norm_num, fun L hL ↦ ?_⟩
    have h1 := hsh L hL
    have hmul : (g₁ * gShear df1S hS).val * L = g₁.val * ((gShear df1S hS).val * L) := by
      simp [Matrix.mul_assoc]
    rw [hmul]
    change (-4 : K) * dfFirstHeavenly (g₁.val * ((gShear df1S hS).val * L)) = universalForm df1M L at h1
    linear_combination -(1 / 4 : K) * h1
  exact hEqM.trans (spEquiv_universalForm_of_gl2Equiv gl2Equiv_df1)

private def dfHusP : Mat4 K := !![1, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0]
private def dfHusA : Mat4 K := !![1, 0, 0, 1 / 2; 0, -(1 / 2), 1, 0; 0, 0, 0, -(1 / 2); 0, -(1 / 2), 0, 0]
private def dfHusB : Mat4 K := !![1, 0, 0, 0; 0, 0, 1, 0; 1, 0, 0, -2; 0, -2, -1, 0]
private def dfHusS : Mat4 K := !![-1, 0, 0, 1 / 3; 0, 0, -(1 / 3), 0; 0, -(1 / 3), -1, 0; 1 / 3, 0, 0, 0]
private def dfHusM : BinaryQuartic K := ![-1, 0, -(2 / 3), 0, 0]
private def dfHusC₁ : Mat4 K := !![-(5 / 6), 0, 0, 1 / 3; 0, -(1 / 3), -(5 / 6), 0; -(1 / 6), 0, 0, 0; 0, 0, 1 / 6, 0]
private def dfHusD₀ : Mat4 K := !![1, 0, 0, 0; 0, 1 / 2, 0, 0; 1, 0, 0, 1 / 2; 0, 1 / 2, -1, 0]
private def dfHusD₁ : Mat4 K := !![0, 0, 0, 1 / 3; 0, 0, 5 / 6, 0; 1 / 6, 0, 0, -(5 / 3); 0, -(5 / 3), -(1 / 6), 0]

omit [IsAlgClosed K] in
private lemma dfHus_htest :
    ∀ U ∈ (test11 : List (Mat4 K)),
      (4 : K) * dfHusain (Matrix.fromRows (dfHusA + dfHusC₁ * U) (dfHusD₀ + dfHusD₁ * U)) =
        universalAffine dfHusM U := by
  intro U hU
  rw [universalAffine, e3G0, adjugate_eq_adj4 (test11_isSymm U hU), trace_G0_mul, trace_G0_mul]
  simp only [test11, List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [dfHusain, frameMinor_4123_fromRows, frameMinor_0523_fromRows, frameMinor_0145_fromRows,
      halfWeylForm, invI, invJ, adj4, det_fin_four, dfHusA, dfHusC₁, dfHusD₀, dfHusD₁, dfHusM,
      Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_zero]
    norm_num

/-- **5. Husain (Petrov type `II`):** `SpEquiv dfHusain (universalForm (repQuartic .II 0))`. -/
theorem spEquiv_dfHusain_universalForm :
    SpEquiv (dfHusain (K := K)) (universalForm (repQuartic .II 0)) := by
  have hP : (dfHusP : Mat4 K).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [dfHusP]
  have hAdet : (dfHusA : Mat4 K).det = 1 / 4 := by rw [det_fin_four]; simp [dfHusA]; ring
  have hA : IsUnit (dfHusA : Mat4 K).det := isUnit_iff_ne_zero.mpr (by rw [hAdet]; norm_num)
  have hinv : (dfHusA : Mat4 K)⁻¹ = dfHusB.transpose := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [dfHusA, dfHusB, Matrix.mul_apply, Fin.sum_univ_four]
  have hAB : (dfHusA : Mat4 K)⁻¹.transpose = dfHusB := by rw [hinv, Matrix.transpose_transpose]
  have hS : (dfHusS : Mat4 K).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [dfHusS]
  have hC₁ : (dfHusA : Mat4 K) * dfHusS = dfHusC₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dfHusA, dfHusS, dfHusC₁, Matrix.mul_apply, Fin.sum_univ_four]
    all_goals norm_num
  have hD₀ : (dfHusP : Mat4 K) * dfHusA = dfHusD₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dfHusP, dfHusA, dfHusD₀, Matrix.mul_apply, Fin.sum_univ_four]
  have hD₁ : (dfHusP : Mat4 K) * dfHusC₁ + dfHusB = dfHusD₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dfHusP, dfHusC₁, dfHusB, dfHusD₁]
    all_goals norm_num
  let g₁ := gTranslate (dfHusP : Mat4 K) hP * gCongr dfHusA hA
  let F_mid : Frame4 K → K := fun L ↦ 4 * dfHusain (g₁.val * L)
  have hF_mid : IsPluckerForm F_mid := (isPluckerForm_dfHusain.pullback g₁).smul 4
  have hquad : ∀ U : Mat4 K, U.IsSymm →
      F_mid (graphFrame U) = (G0 * U).trace + halfWeylForm dfHusM U + ricciForm (-dfHusS) U := by
    intro U hU
    have h01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
    have h02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
    have h03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
    have h12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    have h13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
    have h23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
    dsimp only [F_mid, g₁]
    rw [spPullback_translate_congr_graphFrame isPluckerForm_dfHusain hP hA U, hAdet, hAB, hinv]
    have hdf : ∀ V : Mat4 K, dfHusain (graphFrame V) =
        V 0 0 + V 1 1 + V 0 2 * V 1 3 - V 0 3 * V 1 2 := fun V ↦ by
      simp [dfHusain, frameMinor, graphFrame, det_fin_four, rowIdx]; ring
    rw [hdf]
    simp only [halfWeylForm, ricciForm, dfHusM, dfHusP, dfHusB, dfHusS, G0,
      Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      h01, h02, h03, h12, h13, h23]
    ring
  have htest : ∀ U ∈ (test11 : List (Mat4 K)),
      F_mid ((gShear dfHusS hS).val * graphFrame U) = universalAffine dfHusM U := fun U hU ↦ by
    dsimp only [F_mid, g₁]
    rw [translate_congr_shear_graphFrame hP hA hS hAB hC₁ hD₀ hD₁]
    exact dfHus_htest U hU
  have hsh := spPullback_gShear_eq_universalForm hF_mid hS dfHusM hquad htest
  have hEqM : SpEquiv (dfHusain (K := K)) (universalForm dfHusM) := by
    refine ⟨g₁ * gShear dfHusS hS, 1 / 4, by norm_num, fun L hL ↦ ?_⟩
    have h1 := hsh L hL
    have hmul : (g₁ * gShear dfHusS hS).val * L = g₁.val * ((gShear dfHusS hS).val * L) := by
      simp [Matrix.mul_assoc]
    rw [hmul]
    change (4 : K) * dfHusain (g₁.val * ((gShear dfHusS hS).val * L)) = universalForm dfHusM L at h1
    linear_combination (1 / 4 : K) * h1
  exact hEqM.trans (spEquiv_universalForm_of_gl2Equiv gl2Equiv_dfHus)

private def df6P (α β : K) : Mat4 K := !![0, β, -α, 0; β, 0, 0, 1; -α, 0, 0, 1; 0, 1, 1, 0]
private def df6A (α β : K) : Mat4 K := !![1, 0, 0, 0; 0, 0, 1 / 2, α / 2; 0, 0, -(1 / 2), β / 2; 0, α * β, 0, 0]
private def df6B (α β : K) : Mat4 K :=
  !![1, 0, 0, 0; 0, 0, 2 * β / (α + β), 2 / (α + β); 0, 0, -(2 * α / (α + β)), 2 / (α + β); 0, 1 / (α * β), 0, 0]
private def df6S (α β : K) : Mat4 K :=
  let d1 := 1 / (α + β)
  let d2 := (α - β) / (3 * α * β * (α + β))
  let d3 := 1 / (α * β * (α + β))
  !![0, 0, -d1, -d2; 0, 0, d2, -d3; -d1, d2, 0, 0; -d2, -d3, 0, 0]
private def df6C₁ (α β : K) : Mat4 K :=
  !![0, 0, -(1 / (α + β)), (-α + β) / (3 * α * β * (α + β));
     (-α - 2 * β) / (6 * β * (α + β)), (-2 * α - β) / (6 * α * β * (α + β)), 0, 0;
     (2 * α + β) / (6 * α * (α + β)), (-α - 2 * β) / (6 * α * β * (α + β)), 0, 0;
     0, 0, (α - β) / (3 * (α + β)), -(1 / (α + β))]
private def df6D₀ (α β : K) : Mat4 K :=
  !![0, 0, (α + β) / 2, 0; β, α * β, 0, 0; -α, α * β, 0, 0; 0, 0, 0, (α + β) / 2]
private def df6D₁ (α β : K) : Mat4 K :=
  !![1 / 2, (α - β) / (6 * α * β), 0, 0;
     0, 0, (α + 2 * β) / (3 * (α + β)), (2 * α + β) / (3 * α * (α + β));
     0, 0, (-2 * α - β) / (3 * (α + β)), (α + 2 * β) / (3 * β * (α + β));
     (-α + β) / (6 * α * β), 1 / (2 * α * β), 0, 0]

omit [IsAlgClosed K] in
private lemma df6_matrix_ids {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α + β ≠ 0) :
    df6A α β * df6S α β = df6C₁ α β ∧
    df6P α β * df6A α β = df6D₀ α β ∧
    df6P α β * df6C₁ α β + df6B α β = df6D₁ α β := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [df6A, df6S, df6C₁, Matrix.mul_apply, Fin.sum_univ_four]
    all_goals field_simp [hα, hβ, hαβ]
    all_goals ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [df6P, df6A, df6D₀]
    all_goals ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [df6P, df6C₁, df6B, df6D₁]
    all_goals field_simp [hα, hβ, hαβ]
    all_goals ring

omit [CharZero K] [IsAlgClosed K] in
private lemma df6_htest_single {α β : K}
    {U : Mat4 K} (hU : U.IsSymm)
    (heq : (4 / (α * β * (α + β))) *
        (α * (Matrix.of ![(df6A α β + df6C₁ α β * U) 0, (df6D₀ α β + df6D₁ α β * U) 0,
                          (df6A α β + df6C₁ α β * U) 2, (df6D₀ α β + df6D₁ α β * U) 2]).det +
         β * (Matrix.of ![(df6A α β + df6C₁ α β * U) 0, (df6A α β + df6C₁ α β * U) 1,
                          (df6D₀ α β + df6D₁ α β * U) 0, (df6D₀ α β + df6D₁ α β * U) 1]).det) =
      (U 3 0 - U 2 1 - U 1 2 + U 0 3) + halfWeylForm (df6Quartic α β) U
        - (invI (df6Quartic α β) / 4) * (adj4 U 3 0 - adj4 U 2 1 - adj4 U 1 2 + adj4 U 0 3)
        - invJ (df6Quartic α β) * U.det) :
    (4 / (α * β * (α + β))) *
        dfGeneralHeavenly α β (Matrix.fromRows (df6A α β + df6C₁ α β * U) (df6D₀ α β + df6D₁ α β * U)) =
      universalAffine (df6Quartic α β) U := by
  rw [dfGeneralHeavenly, frameMinor_0426_fromRows, frameMinor_0145_fromRows,
    universalAffine, e3G0, adjugate_eq_adj4 hU, trace_G0_mul, trace_G0_mul]
  exact heq

omit [IsAlgClosed K] in
private lemma df6_htest_a {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α + β ≠ 0) :
    ∀ U ∈ ([!![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
            !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
            !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1],
            !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0],
            !![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
            !![1, 0, 1, 0; 0, 1, 0, 0; 1, 0, 1, 0; 0, 0, 0, 1]] : List (Mat4 K)),
      (4 / (α * β * (α + β))) *
        dfGeneralHeavenly α β (Matrix.fromRows (df6A α β + df6C₁ α β * U) (df6D₀ α β + df6D₁ α β * U)) =
      universalAffine (df6Quartic α β) U := by
  intro U hU
  have hsym : U.IsSymm := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)
  apply df6_htest_single hsym
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [halfWeylForm, invI, invJ, adj4, det_fin_four, df6Quartic, df6A, df6C₁, df6D₀, df6D₁,
      Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_zero]
    field_simp [hα, hβ, hαβ]; ring

omit [IsAlgClosed K] in
private lemma df6_htest_b {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α + β ≠ 0) :
    ∀ U ∈ ([!![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 1],
            !![1, 0, 0, 0; 0, 1, 1, 0; 0, 1, 1, 0; 0, 0, 0, 1],
            !![1, 0, 0, 0; 0, 1, 0, 1; 0, 0, 1, 0; 0, 1, 0, 1],
            !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 1; 0, 0, 1, 1],
            !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]] : List (Mat4 K)),
      (4 / (α * β * (α + β))) *
        dfGeneralHeavenly α β (Matrix.fromRows (df6A α β + df6C₁ α β * U) (df6D₀ α β + df6D₁ α β * U)) =
      universalAffine (df6Quartic α β) U := by
  intro U hU
  have hsym : U.IsSymm := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl | rfl | rfl | rfl <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)
  apply df6_htest_single hsym
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl | rfl | rfl | rfl <;>
  · simp only [halfWeylForm, invI, invJ, adj4, det_fin_four, df6Quartic, df6A, df6C₁, df6D₀, df6D₁,
      Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_zero]
    field_simp [hα, hβ, hαβ]; ring

omit [IsAlgClosed K] in
/-- **6. General heavenly (Petrov type `I`):** for `α, β, α + β ≠ 0`,
`SpEquiv (dfGeneralHeavenly α β) (universalForm (df6Quartic α β))`. -/
theorem spEquiv_dfGeneralHeavenly_universalForm {α β : K}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α + β ≠ 0) :
    SpEquiv (dfGeneralHeavenly α β) (universalForm (df6Quartic α β)) := by
  have hP : (df6P α β).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [df6P]
  have hAdet : (df6A α β).det = α * β * (α + β) / 4 := by rw [det_fin_four]; simp [df6A]; ring
  have hAdet_ne : (df6A α β).det ≠ 0 := by
    rw [hAdet]; exact div_ne_zero (mul_ne_zero (mul_ne_zero hα hβ) hαβ) (by norm_num)
  have hA : IsUnit (df6A α β).det := isUnit_iff_ne_zero.mpr hAdet_ne
  have hinv : (df6A α β)⁻¹ = (df6B α β).transpose := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [df6A, df6B, Matrix.mul_apply, Fin.sum_univ_four]
    all_goals field_simp [hα, hβ, hαβ]
    all_goals ring
  have hAB : (df6A α β)⁻¹.transpose = df6B α β := by rw [hinv, Matrix.transpose_transpose]
  have hS : (df6S α β).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [df6S]
  obtain ⟨hC₁, hD₀, hD₁⟩ := df6_matrix_ids hα hβ hαβ
  let c : K := 4 / (α * β * (α + β))
  have hc : c ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero hα hβ) hαβ)
  have hcA : c * (df6A α β).det = 1 := by
    rw [hAdet]; dsimp only [c]; field_simp [hα, hβ, hαβ]
  let g₁ := gTranslate (df6P α β) hP * gCongr (df6A α β) hA
  let F_mid : Frame4 K → K := fun L ↦ c * dfGeneralHeavenly α β (g₁.val * L)
  have hF_mid : IsPluckerForm F_mid := (isPluckerForm_dfGeneralHeavenly α β |>.pullback g₁).smul c
  have hquad : ∀ U : Mat4 K, U.IsSymm →
      F_mid (graphFrame U) = (G0 * U).trace + halfWeylForm (df6Quartic α β) U + ricciForm (-df6S α β) U := by
    intro U hU
    have h01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
    have h02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
    have h03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
    have h12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    have h13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
    have h23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
    dsimp only [F_mid, g₁]
    rw [spPullback_translate_congr_graphFrame (isPluckerForm_dfGeneralHeavenly α β) hP hA U,
      ← mul_assoc, hcA, one_mul, hAB, hinv]
    have hdf : ∀ V : Mat4 K, dfGeneralHeavenly α β (graphFrame V) =
        α * (V 0 1 * V 2 3 - V 0 3 * V 2 1) + β * (V 0 2 * V 1 3 - V 0 3 * V 1 2) := fun V ↦ by
      simp [dfGeneralHeavenly, frameMinor, graphFrame, det_fin_four, rowIdx]; left; ring
    rw [hdf]
    simp only [halfWeylForm, ricciForm, df6Quartic, df6P, df6B, df6S, G0,
      Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      h01, h02, h03, h12, h13, h23]
    field_simp [hα, hβ, hαβ]; ring
  have htest : ∀ U ∈ (test11 : List (Mat4 K)),
      F_mid ((gShear (df6S α β) hS).val * graphFrame U) = universalAffine (df6Quartic α β) U := by
    intro U hU
    dsimp only [F_mid, g₁]
    rw [translate_congr_shear_graphFrame hP hA hS hAB hC₁ hD₀ hD₁]
    simp only [test11, List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact df6_htest_a hα hβ hαβ _ (by simp)
    · exact df6_htest_a hα hβ hαβ _ (by simp)
    · exact df6_htest_a hα hβ hαβ _ (by simp)
    · exact df6_htest_a hα hβ hαβ _ (by simp)
    · exact df6_htest_a hα hβ hαβ _ (by simp)
    · exact df6_htest_a hα hβ hαβ _ (by simp)
    · exact df6_htest_b hα hβ hαβ _ (by simp)
    · exact df6_htest_b hα hβ hαβ _ (by simp)
    · exact df6_htest_b hα hβ hαβ _ (by simp)
    · exact df6_htest_b hα hβ hαβ _ (by simp)
    · exact df6_htest_b hα hβ hαβ _ (by simp)
  have hsh := spPullback_gShear_eq_universalForm hF_mid hS (df6Quartic α β) hquad htest
  refine ⟨g₁ * gShear (df6S α β) hS, c⁻¹, inv_ne_zero hc, fun L hL ↦ ?_⟩
  have h1 := hsh L hL
  have hmul : (g₁ * gShear (df6S α β) hS).val * L = g₁.val * ((gShear (df6S α β) hS).val * L) := by
    simp [Matrix.mul_assoc]
  rw [hmul]
  change c * dfGeneralHeavenly α β (g₁.val * ((gShear (df6S α β) hS).val * L)) = universalForm (df6Quartic α β) L at h1
  have := congrArg (c⁻¹ * ·) h1
  simpa [← mul_assoc, inv_mul_cancel₀ hc] using this

end SixDFEquivalences

section MainTheorems

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
/-- Every universal normal form `universalForm M` has `baseFrame` as a nondegenerate point. -/
theorem isNondegenPoint_universalForm_baseFrame (M : BinaryQuartic K) :
    IsNondegenPoint (universalForm M) baseFrame := by
  refine ⟨isLagrangian_graphFrame isSymm_zero, ?_, 1, by simp [baseFrame, graphFrame], ?_⟩
  · rw [baseFrame, universalForm_graphFrame M isSymm_zero]
    simp [universalAffine, halfWeylForm, e3G0]
  · have hdec : ∀ U : Mat4 K, U.IsSymm →
        spPullback (1 : symplecticGroup (Fin 4) K)⁻¹ (universalForm M) (graphFrame U) =
          0 + (G0 * U).trace + halfWeylForm M U + oppHalfWeylForm 0 U + ricciForm 0 U +
            ((-(invI M / 4) • G0) * U.adjugate).trace + (-invJ M) * U.det := fun U hU ↦ by
      simp only [inv_one, spPullback_one, universalForm_graphFrame M hU, universalAffine, e3G0,
        oppHalfWeylForm, halfWeylForm, ricciForm, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero, Pi.zero_apply]
      ring
    have hsym := (affine_decomp_derivs G0_isSymm hdec).2.2.1
    rw [hsym, G0_det]; exact one_ne_zero

/-- **Theorem 1.2(i) (Homogeneity):** for every binary quartic `M`, the stabilizer
`Stab_{Sp(8, K)}(X_M)` acts transitively on the nondegenerate locus `X_M^{nd}`. -/
theorem thm_1_2_homogeneity (M : BinaryQuartic K) :
    IsSpTransitive (universalForm M) := by
  obtain ⟨t, ht, _⟩ := existsUnique_petrovType M
  cases t with
  | O =>
    exact isSpTransitive_of_spEquiv
      ((spEquiv_universalForm_of_gl2Equiv ht).trans spEquiv_dfWave_universalForm.symm)
      dfWave_transitive
  | N =>
    exact isSpTransitive_of_spEquiv
      ((spEquiv_universalForm_of_gl2Equiv ht).trans spEquiv_dfSecondHeavenly_universalForm.symm)
      dfSecondHeavenly_transitive
  | III =>
    exact isSpTransitive_of_spEquiv
      ((spEquiv_universalForm_of_gl2Equiv ht).trans spEquiv_dfModifiedHeavenly_universalForm.symm)
      dfModifiedHeavenly_transitive
  | D =>
    exact isSpTransitive_of_spEquiv
      ((spEquiv_universalForm_of_gl2Equiv ht).trans spEquiv_dfFirstHeavenly_universalForm.symm)
      dfFirstHeavenly_transitive
  | II =>
    exact isSpTransitive_of_spEquiv
      ((spEquiv_universalForm_of_gl2Equiv ht).trans spEquiv_dfHusain_universalForm.symm)
      dfHusain_transitive
  | I =>
    obtain ⟨μ, hμ, hEq⟩ := ht
    have hα : 1 - 3 * μ ≠ 0 := fun h ↦ hμ (by linear_combination (1 + 3 * μ) * h)
    have hβ : 1 + 3 * μ ≠ 0 := fun h ↦ hμ (by linear_combination (1 - 3 * μ) * h)
    have hαβ : (1 - 3 * μ) + (1 + 3 * μ) ≠ 0 := by
      rw [show (1 - 3 * μ) + (1 + 3 * μ) = (2 : K) by ring]; norm_num
    have hsp : SpEquiv (universalForm M) (dfGeneralHeavenly (1 - 3 * μ) (1 + 3 * μ)) :=
      ((spEquiv_universalForm_of_gl2Equiv hEq).trans
        (spEquiv_universalForm_of_gl2Equiv (gl2Equiv_df6Quartic_repI hμ).symm)).trans
        (spEquiv_dfGeneralHeavenly_universalForm hα hβ hαβ).symm
    exact isSpTransitive_of_spEquiv hsp (dfGeneralHeavenly_transitive hα hβ hαβ)

/-- **Unconditional GT-integrability of every `X_M`:** every universal normal form
`universalForm M` is formally GT-integrable on `LG(4, 8)`, proved directly in Lean without
external `[DF10]` input. -/
theorem universalForm_isGTIntegrable (M : BinaryQuartic K) :
    IsGTIntegrable (universalForm M) := by
  refine isGTIntegrable_of_transitive (isPluckerForm_universalForm M)
    (isNondegenPoint_universalForm_baseFrame M) (passesGTAt0_universalForm M) ?_
  intro L hL
  obtain ⟨h, hh, A, _, hmove⟩ := thm_1_2_homogeneity M L baseFrame hL (isNondegenPoint_universalForm_baseFrame M)
  refine ⟨h, hh, ?_⟩
  rw [hmove]
  ext i j; simp [baseFrame, graphFrame, Matrix.toRows₂, Matrix.mul_apply]

/-- **Theorem 1.2(i) for any GT-integrable hypersurface:** `Stab_{Sp(8, K)}(X)` acts transitively
on `X^{nd}`. -/
theorem thm_1_2_homogeneity_of_isGTIntegrable {F : Frame4 K → K} (hGT : IsGTIntegrable F) :
    IsSpTransitive F := by
  obtain ⟨M, hsp⟩ := thm_1_1_prolongation_normal_form hGT
  exact isSpTransitive_of_spEquiv hsp (thm_1_2_homogeneity M)

/-- **Theorem 1.2(ii) (Complete `GL₂(K)`-orbit invariant):**
`SpEquiv (universalForm M) (universalForm M') ↔ GL2Equiv M M'`. -/
theorem thm_1_2_orbit_invariant (M M' : BinaryQuartic K) :
    SpEquiv (universalForm M) (universalForm M') ↔ GL2Equiv M M' := by
  constructor
  · rintro ⟨g, c, hc, hrel⟩
    have hnd_g0 : IsNondegenPoint (universalForm M) (g.val * baseFrame) := by
      have hrel' : ∀ L : Frame4 K, IsLagrangian L →
          universalForm M' L = c⁻¹ * spPullback g (universalForm M) L := fun L hL ↦ by
        have := congrArg (c⁻¹ * ·) (hrel L hL).symm
        simpa [spPullback, ← mul_assoc, inv_mul_cancel₀ hc] using this
      have h0 := isNondegenPoint_universalForm_baseFrame M'
      rw [isNondegenPoint_scale (inv_ne_zero hc) hrel', isNondegenPoint_spPullback] at h0
      exact h0
    obtain ⟨h, ⟨d, hd, hstab⟩, A, _, hmove⟩ :=
      thm_1_2_homogeneity M (g.val * baseFrame) baseFrame hnd_g0
        (isNondegenPoint_universalForm_baseFrame M)
    have hfix : Matrix.toRows₂ ((h * g).val * baseFrame) = 0 := by
      have hm : (h * g).val * (baseFrame : Frame4 K) = h.val * (g.val * baseFrame) := by
        change (h.val * g.val) * baseFrame = _; rw [Matrix.mul_assoc]
      rw [hm, hmove]
      ext i j; simp [baseFrame, graphFrame, Matrix.toRows₂, Matrix.mul_apply]
    refine prop_7_1_isotropy (g := h * g) (mul_ne_zero hd hc) hfix (fun L hL ↦ ?_)
    have hm : (h * g).val * L = h.val * (g.val * L) := by simp [Matrix.mul_assoc]
    rw [hm, hstab (g.val * L) (isLagrangian_mul_sp g hL), hrel L hL, mul_assoc]
  · exact spEquiv_universalForm_of_gl2Equiv

/-- **Theorem 1.3 (Realization):** all six Doubrov–Ferapontov normal forms are unconditionally
GT-integrable and `Sp(8, K)`-equivalent to the universal normal forms of their corresponding
Petrov types, and every type-`I` representative `repQuartic .I μ` (`1 - 9 μ² ≠ 0`) is realized by
`dfGeneralHeavenly (1 - 3 μ) (1 + 3 μ)`. -/
theorem thm_1_3_six_df_realization :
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
      SpEquiv (dfGeneralHeavenly (1 - 3 * μ) (1 + 3 * μ)) (universalForm (repQuartic .I μ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    spEquiv_dfWave_universalForm,
    spEquiv_dfSecondHeavenly_universalForm,
    spEquiv_dfModifiedHeavenly_universalForm,
    spEquiv_dfFirstHeavenly_universalForm,
    spEquiv_dfHusain_universalForm, ?_⟩
  · exact isGTIntegrable_of_spEquiv (isPluckerForm_universalForm _) isPluckerForm_dfWave
      spEquiv_dfWave_universalForm.symm (universalForm_isGTIntegrable _)
  · exact isGTIntegrable_of_spEquiv (isPluckerForm_universalForm _) isPluckerForm_dfSecondHeavenly
      spEquiv_dfSecondHeavenly_universalForm.symm (universalForm_isGTIntegrable _)
  · exact isGTIntegrable_of_spEquiv (isPluckerForm_universalForm _) isPluckerForm_dfModifiedHeavenly
      spEquiv_dfModifiedHeavenly_universalForm.symm (universalForm_isGTIntegrable _)
  · exact isGTIntegrable_of_spEquiv (isPluckerForm_universalForm _) isPluckerForm_dfFirstHeavenly
      spEquiv_dfFirstHeavenly_universalForm.symm (universalForm_isGTIntegrable _)
  · exact isGTIntegrable_of_spEquiv (isPluckerForm_universalForm _) isPluckerForm_dfHusain
      spEquiv_dfHusain_universalForm.symm (universalForm_isGTIntegrable _)
  · intro α β hα hβ hαβ
    exact isGTIntegrable_of_spEquiv (isPluckerForm_universalForm _)
      (isPluckerForm_dfGeneralHeavenly α β)
      (spEquiv_dfGeneralHeavenly_universalForm hα hβ hαβ).symm (universalForm_isGTIntegrable _)
  · intro μ hμ
    have hα : 1 - 3 * μ ≠ 0 := fun h ↦ hμ (by linear_combination (1 + 3 * μ) * h)
    have hβ : 1 + 3 * μ ≠ 0 := fun h ↦ hμ (by linear_combination (1 - 3 * μ) * h)
    have hαβ : (1 - 3 * μ) + (1 + 3 * μ) ≠ 0 := by
      rw [show (1 - 3 * μ) + (1 + 3 * μ) = (2 : K) by ring]; norm_num
    exact (spEquiv_dfGeneralHeavenly_universalForm hα hβ hαβ).trans
      (spEquiv_universalForm_of_gl2Equiv (gl2Equiv_df6Quartic_repI hμ))

/-- Two general heavenly equations are `Sp(8, K)`-equivalent iff their parameters `(α, β, -(α+β))`
agree up to a nonzero scalar and a permutation in `S₃`. -/
theorem spEquiv_dfGeneralHeavenly_iff {α₁ β₁ α₂ β₂ : K}
    (hα₁ : α₁ ≠ 0) (hβ₁ : β₁ ≠ 0) (hαβ₁ : α₁ + β₁ ≠ 0)
    (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0) (hαβ₂ : α₂ + β₂ ≠ 0) :
    SpEquiv (dfGeneralHeavenly α₁ β₁) (dfGeneralHeavenly α₂ β₂) ↔
      ParamPermEquiv α₁ β₁ α₂ β₂ := by
  have h1 := spEquiv_dfGeneralHeavenly_universalForm hα₁ hβ₁ hαβ₁
  have h2 := spEquiv_dfGeneralHeavenly_universalForm hα₂ hβ₂ hαβ₂
  rw [← gl2Equiv_df6Quartic_iff hα₁ hβ₁ hαβ₁ hα₂ hβ₂ hαβ₂, ← thm_1_2_orbit_invariant]
  exact ⟨fun h ↦ (h1.symm.trans h).trans h2, fun h ↦ (h1.trans h).trans h2.symm⟩

/-- **Theorem 1.3 (Classification, pairwise inequivalence, and `S₃` modulus):**
1. Every formally GT-integrable 4D SMA hypersurface is `Sp(8, K)`-equivalent to one of the six
   Doubrov–Ferapontov normal forms;
2. The six Doubrov–Ferapontov Petrov families are pairwise `Sp(8, K)`-inequivalent;
3. Two general heavenly equations are `Sp(8, K)`-equivalent iff their parameter triples
   `(α, β, -(α + β))` agree up to a nonzero scalar and a permutation in `S₃`. -/
theorem thm_1_3_six_df_classification :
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
        ParamPermEquiv α₁ β₁ α₂ β₂)) := by
  have hneq : ∀ {F₁ F₂ : Frame4 K → K} {M₁ M₂ : BinaryQuartic K} {t₁ t₂ : PetrovType},
      SpEquiv F₁ (universalForm M₁) → SpEquiv F₂ (universalForm M₂) →
      HasPetrovType M₁ t₁ → HasPetrovType M₂ t₂ → t₁ ≠ t₂ → ¬ SpEquiv F₁ F₂ := by
    intro F₁ F₂ M₁ M₂ t₁ t₂ h1 h2 ht1 ht2 hne hsp
    have hgl : GL2Equiv M₁ M₂ :=
      (thm_1_2_orbit_invariant M₁ M₂).mp ((h1.symm.trans hsp).trans h2)
    have ht1' : HasPetrovType M₁ t₂ := by
      cases t₂ with
      | O => exact hgl.trans ht2
      | N => exact hgl.trans ht2
      | III => exact hgl.trans ht2
      | D => exact hgl.trans ht2
      | II => exact hgl.trans ht2
      | I => obtain ⟨μ, hμ, hM2⟩ := ht2; exact ⟨μ, hμ, hgl.trans hM2⟩
    exact hne (petrovType_unique ht1 ht1')
  have hO : HasPetrovType (repQuartic .O (0 : K)) .O := GL2Equiv.refl _
  have hN : HasPetrovType (repQuartic .N (0 : K)) .N := GL2Equiv.refl _
  have hIII : HasPetrovType (repQuartic .III (0 : K)) .III := GL2Equiv.refl _
  have hD : HasPetrovType (repQuartic .D (0 : K)) .D := GL2Equiv.refl _
  have hII : HasPetrovType (repQuartic .II (0 : K)) .II := GL2Equiv.refl _
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro F hGT
    obtain ⟨M, hsp⟩ := thm_1_1_prolongation_normal_form hGT
    obtain ⟨t, ht, _⟩ := existsUnique_petrovType M
    cases t with
    | O => left; exact (hsp.trans (spEquiv_universalForm_of_gl2Equiv ht)).trans spEquiv_dfWave_universalForm.symm
    | N => right; left; exact (hsp.trans (spEquiv_universalForm_of_gl2Equiv ht)).trans spEquiv_dfSecondHeavenly_universalForm.symm
    | III => right; right; left; exact (hsp.trans (spEquiv_universalForm_of_gl2Equiv ht)).trans spEquiv_dfModifiedHeavenly_universalForm.symm
    | D => right; right; right; left; exact (hsp.trans (spEquiv_universalForm_of_gl2Equiv ht)).trans spEquiv_dfFirstHeavenly_universalForm.symm
    | II => right; right; right; right; left; exact (hsp.trans (spEquiv_universalForm_of_gl2Equiv ht)).trans spEquiv_dfHusain_universalForm.symm
    | I =>
      obtain ⟨μ, hμ, hEq⟩ := ht
      have hα : 1 - 3 * μ ≠ 0 := fun h ↦ hμ (by linear_combination (1 + 3 * μ) * h)
      have hβ : 1 + 3 * μ ≠ 0 := fun h ↦ hμ (by linear_combination (1 - 3 * μ) * h)
      have hαβ : (1 - 3 * μ) + (1 + 3 * μ) ≠ 0 := by
        rw [show (1 - 3 * μ) + (1 + 3 * μ) = (2 : K) by ring]; norm_num
      right; right; right; right; right
      refine ⟨1 - 3 * μ, 1 + 3 * μ, hα, hβ, hαβ, ?_⟩
      exact ((hsp.trans (spEquiv_universalForm_of_gl2Equiv hEq)).trans
        (spEquiv_universalForm_of_gl2Equiv (gl2Equiv_df6Quartic_repI hμ).symm)).trans
        (spEquiv_dfGeneralHeavenly_universalForm hα hβ hαβ).symm
  · exact hneq spEquiv_dfWave_universalForm spEquiv_dfSecondHeavenly_universalForm hO hN (by decide)
  · exact hneq spEquiv_dfWave_universalForm spEquiv_dfModifiedHeavenly_universalForm hO hIII (by decide)
  · exact hneq spEquiv_dfWave_universalForm spEquiv_dfFirstHeavenly_universalForm hO hD (by decide)
  · exact hneq spEquiv_dfWave_universalForm spEquiv_dfHusain_universalForm hO hII (by decide)
  · exact fun α β hα hβ hαβ ↦ hneq spEquiv_dfWave_universalForm
      (spEquiv_dfGeneralHeavenly_universalForm hα hβ hαβ) hO (hasPetrovType_df6Quartic hα hβ hαβ) (by decide)
  · exact hneq spEquiv_dfSecondHeavenly_universalForm spEquiv_dfModifiedHeavenly_universalForm hN hIII (by decide)
  · exact hneq spEquiv_dfSecondHeavenly_universalForm spEquiv_dfFirstHeavenly_universalForm hN hD (by decide)
  · exact hneq spEquiv_dfSecondHeavenly_universalForm spEquiv_dfHusain_universalForm hN hII (by decide)
  · exact fun α β hα hβ hαβ ↦ hneq spEquiv_dfSecondHeavenly_universalForm
      (spEquiv_dfGeneralHeavenly_universalForm hα hβ hαβ) hN (hasPetrovType_df6Quartic hα hβ hαβ) (by decide)
  · exact hneq spEquiv_dfModifiedHeavenly_universalForm spEquiv_dfFirstHeavenly_universalForm hIII hD (by decide)
  · exact hneq spEquiv_dfModifiedHeavenly_universalForm spEquiv_dfHusain_universalForm hIII hII (by decide)
  · exact fun α β hα hβ hαβ ↦ hneq spEquiv_dfModifiedHeavenly_universalForm
      (spEquiv_dfGeneralHeavenly_universalForm hα hβ hαβ) hIII (hasPetrovType_df6Quartic hα hβ hαβ) (by decide)
  · exact hneq spEquiv_dfFirstHeavenly_universalForm spEquiv_dfHusain_universalForm hD hII (by decide)
  · exact fun α β hα hβ hαβ ↦ hneq spEquiv_dfFirstHeavenly_universalForm
      (spEquiv_dfGeneralHeavenly_universalForm hα hβ hαβ) hD (hasPetrovType_df6Quartic hα hβ hαβ) (by decide)
  · exact fun α β hα hβ hαβ ↦ hneq spEquiv_dfHusain_universalForm
      (spEquiv_dfGeneralHeavenly_universalForm hα hβ hαβ) hII (hasPetrovType_df6Quartic hα hβ hαβ) (by decide)
  · exact fun α₁ β₁ α₂ β₂ hα₁ hβ₁ hαβ₁ hα₂ hβ₂ hαβ₂ ↦
      spEquiv_dfGeneralHeavenly_iff hα₁ hβ₁ hαβ₁ hα₂ hβ₂ hαβ₂

end MainTheorems

end Sma4D
