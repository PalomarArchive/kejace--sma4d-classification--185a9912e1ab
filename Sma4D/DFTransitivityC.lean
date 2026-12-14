module

public import Sma4D.Defs
public import Sma4D.SymplecticCharts
public import Sma4D.GTInvariance
public import Sma4D.DFTransitivityA
public import Sma4D.DFTransitivityB

/-!
# Global `Sp(8, K)`-Transitivity for Husain and Modified Heavenly Equations

This module proves global `Sp(8, K)`-stabilizer transitivity on the nondegenerate locus
`X_F^{nd}` for the remaining two Doubrov–Ferapontov normal forms over `[Field K] [CharZero K]
[IsAlgClosed K]`:

1. **Husain equation** (`dfHusain`, Petrov type `II`): via an explicit `Sp(8, K)` equivalence
   over an algebraically closed field (`i² = -1`) to the canonical form
   `dfHusainZ(L) = L_{0423} + L_{0145}` (affine equation `u₀₁ + u₀₂ u₁₃ - u₀₃ u₁₂ = 0`),
   whose stabilizer contains `SL₂(0, 4) × SL₂(1, 5)`, `SL₂(2, 3)`, and lower-right translations.
2. **Modified heavenly equation** (`dfModifiedHeavenly`, Petrov type `III`): whose stabilizer
   contains `SL₂(0, 4)` (eliminating `0 ∈ S` and moving every singleton chart `{1}, {2}, {3}`
   into the affine chart `S = ∅`), while all charts `S ⊆ {1, 2, 3}` with `|S| ≥ 2` have
   vanishing symbol determinant.

Together with `DFTransitivityA` and `DFTransitivityB`, all 6 Doubrov–Ferapontov normal forms
are proved `Sp(8, K)`-homogeneous on their nondegenerate loci.
-/

@[expose] public section

namespace Sma4D

/-! ## 1. Husain equation (`dfHusain`): global transitivity -/

section Husain

variable {K : Type*} [Field K] [CharZero K]

/-- Split-coordinate Husain Plücker form `L_{0423} + L_{0145}`
(affine form `u₀₁ + u₀₂ u₁₃ - u₀₃ u₁₂ = 0`). -/
def dfHusainZ (L : Frame4 K) : K :=
  frameMinor ![0, 4, 2, 3] L + frameMinor ![0, 1, 4, 5] L

omit [CharZero K] in
theorem isPluckerForm_dfHusainZ : IsPluckerForm (dfHusainZ (K := K)) :=
  ⟨[(1, ![0, 4, 2, 3]), (1, ![0, 1, 4, 5])], fun L ↦ by simp [dfHusainZ]⟩

omit [CharZero K] in
private theorem dfHusainZ_graphFrame {V : Mat4 K} (hV : V.IsSymm) :
    dfHusainZ (graphFrame V) = V 0 1 + V 0 2 * V 1 3 - V 0 3 * V 1 2 := by
  have h01 : V 1 0 = V 0 1 := congrFun (congrFun hV 0) 1
  simp [dfHusainZ, frameMinor, det_fin_four, graphFrame, rowIdx, h01]; ring

omit [CharZero K] in
private theorem dfHusain_graphFrame {V : Mat4 K} (hV : V.IsSymm) :
    dfHusain (graphFrame V) = V 0 0 + V 1 1 + V 0 2 * V 1 3 - V 0 3 * V 1 2 := by
  have h01 : V 1 0 = V 0 1 := congrFun (congrFun hV 0) 1
  simp [dfHusain, frameMinor, det_fin_four, graphFrame, rowIdx, h01]; ring

/-- Over an algebraically closed field, `dfHusain` is `Sp(8, K)`-equivalent to `dfHusainZ`. -/
theorem spEquiv_dfHusain_dfHusainZ [IsAlgClosed K] :
    SpEquiv (dfHusain (K := K)) (dfHusainZ (K := K)) := by
  obtain ⟨ii, hii⟩ := exists_sq_eq (K := K) (-1)
  have h2i : (2 * ii : K) ≠ 0 := mul_ne_zero two_ne_zero (by
    intro h0; have : (-1 : K) = 0 := by rw [← hii, h0]; ring
    norm_num at this)
  -- Take `A⁻¹ = block4 !![1, ii; 1, -ii] 0 0 !![2*ii, 0; 0, 1]`, so `det A⁻¹ = 4`
  set Ainv : Mat4 K := !![1, ii, 0, 0; 1, -ii, 0, 0; 0, 0, 2 * ii, 0; 0, 0, 0, 1]
  have hAinv_det : Ainv.det = 4 := by
    have h1 : Ainv.det = -4 * ii ^ 2 := by simp [Ainv, det_fin_four]; ring
    rw [h1, hii]; ring
  have hAinv_u : IsUnit Ainv.det := isUnit_iff_ne_zero.mpr (by rw [hAinv_det]; norm_num)
  set A : Mat4 K := Ainv⁻¹
  have hAdet : A.det = 1 / 4 := by
    have h1 : Ainv.det * A.det = 1 := by
      rw [← Matrix.det_mul, Matrix.mul_nonsing_inv Ainv hAinv_u, Matrix.det_one]
    rw [hAinv_det] at h1
    field_simp; linear_combination h1
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr (by rw [hAdet]; norm_num)
  have hA_inv : A⁻¹ = Ainv := by
    apply Matrix.inv_eq_right_inv
    exact Matrix.nonsing_inv_mul Ainv hAinv_u
  refine ⟨gCongr A hAu, 1, one_ne_zero, ?_⟩
  have hpl : IsPluckerForm (spPullback (gCongr A hAu) dfHusain) :=
    isPluckerForm_dfHusain.pullback _
  intro L hL
  rw [one_mul]
  refine (IsPluckerForm.eq_on_lagrangian_of_eq_on_symm hpl isPluckerForm_dfHusainZ
    fun U hU ↦ ?_) L hL
  rw [spPullback_gCongr_graphFrame isPluckerForm_dfHusain A hAu U, hAdet, hA_inv]
  have hUs : (Ainv.transpose * U * Ainv).IsSymm := by
    show (Ainv.transpose * U * Ainv).transpose = _
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hU.eq, Matrix.mul_assoc]
  rw [dfHusain_graphFrame hUs, dfHusainZ_graphFrame hU]
  have h01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
  have h02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
  have h03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
  have h12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
  have h13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
  simp only [Ainv, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
    h01, h02, h03, h12, h13]
  have h4 : (1 / 4 : K) * (4 * (U 0 1 + U 0 2 * U 1 3 - U 0 3 * U 1 2)) =
      U 0 1 + U 0 2 * U 1 3 - U 0 3 * U 1 2 := by ring
  rw [← h4]; congr 1
  ring_nf; rw [hii]; ring

/-- Partial Legendre transform on any subset `S₁ ⊆ {0, 1}` preserves `dfHusainZ` identically. -/
private theorem gPartialLeg_sub01_mem_stab_dfHusainZ (S₁ : Finset (Fin 4))
    (hS₁ : ∀ i ∈ S₁, i = 0 ∨ i = 1) : InSpStab (dfHusainZ (K := K)) (gPartialLeg S₁) := by
  refine ⟨1, one_ne_zero, fun L _ ↦ ?_⟩
  rw [one_mul]
  change dfHusainZ ((gPartialLeg S₁).val * L) = dfHusainZ L
  have hrow : ∀ r : Fin 8,
      ((gPartialLeg (K := K) S₁).val * L) (rowIdx r) =
        match r with
        | ⟨0, _⟩ => if (0 : Fin 4) ∈ S₁ then L (rowIdx 4) else L (rowIdx 0)
        | ⟨1, _⟩ => if (1 : Fin 4) ∈ S₁ then L (rowIdx 5) else L (rowIdx 1)
        | ⟨2, _⟩ => L (rowIdx 2)
        | ⟨3, _⟩ => L (rowIdx 3)
        | ⟨4, _⟩ => if (0 : Fin 4) ∈ S₁ then -L (rowIdx 0) else L (rowIdx 4)
        | ⟨5, _⟩ => if (1 : Fin 4) ∈ S₁ then -L (rowIdx 1) else L (rowIdx 5)
        | ⟨6, _⟩ => L (rowIdx 6)
        | ⟨7, _⟩ => L (rowIdx 7) := by
    have h2 : (2 : Fin 4) ∉ S₁ := fun h ↦ by rcases hS₁ 2 h with h | h <;> exact absurd h (by decide)
    have h3 : (3 : Fin 4) ∉ S₁ := fun h ↦ by rcases hS₁ 3 h with h | h <;> exact absurd h (by decide)
    intro r; ext j
    fin_cases r <;>
      (by_cases h0 : (0 : Fin 4) ∈ S₁ <;> by_cases h1 : (1 : Fin 4) ∈ S₁ <;>
        simp [gPartialLeg, rowIdx, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four,
          h0, h1, h2, h3])
  have hm1 : frameMinor ![0, 4, 2, 3] ((gPartialLeg S₁).val * L) = frameMinor ![0, 4, 2, 3] L := by
    by_cases h0 : (0 : Fin 4) ∈ S₁
    · have hsub : (((gPartialLeg S₁).val * L).submatrix (fun i ↦ rowIdx (![0, 4, 2, 3] i)) id) =
          (!![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Mat4 K) *
            (L.submatrix (fun i ↦ rowIdx (![0, 4, 2, 3] i)) id) := by
        ext i j; fin_cases i
        · simpa [Matrix.mul_apply, Fin.sum_univ_four, h0] using congrFun (hrow 0) j
        · simpa [Matrix.mul_apply, Fin.sum_univ_four, h0] using congrFun (hrow 4) j
        · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 2) j
        · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 3) j
      rw [frameMinor, hsub, Matrix.det_mul, show (!![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Mat4 K).det = 1 by
        simp [det_fin_four], one_mul]; rfl
    · rw [frameMinor, frameMinor]; congr 1; ext i j; fin_cases i
      · simpa [h0] using congrFun (hrow 0) j
      · simpa [h0] using congrFun (hrow 4) j
      · exact congrFun (hrow 2) j
      · exact congrFun (hrow 3) j
  have hm2 : frameMinor ![0, 1, 4, 5] ((gPartialLeg S₁).val * L) = frameMinor ![0, 1, 4, 5] L := by
    let c0 : K := if (0 : Fin 4) ∈ S₁ then 1 else 0
    let c1 : K := if (1 : Fin 4) ∈ S₁ then 1 else 0
    set M : Mat4 K := !![1 - c0, 0, c0, 0; 0, 1 - c1, 0, c1; -c0, 0, 1 - c0, 0; 0, -c1, 0, 1 - c1]
    have hMdet : M.det = 1 := by
      by_cases h0 : (0 : Fin 4) ∈ S₁ <;> by_cases h1 : (1 : Fin 4) ∈ S₁ <;>
        simp [M, c0, c1, h0, h1, det_fin_four]
    have hsub : (((gPartialLeg S₁).val * L).submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id) =
        M * (L.submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id) := by
      by_cases h0 : (0 : Fin 4) ∈ S₁ <;> by_cases h1 : (1 : Fin 4) ∈ S₁ <;>
        (ext i j; fin_cases i
         · simpa [M, c0, c1, h0, h1, Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 0) j
         · simpa [M, c0, c1, h0, h1, Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 1) j
         · simpa [M, c0, c1, h0, h1, Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 4) j
         · simpa [M, c0, c1, h0, h1, Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 5) j)
    rw [frameMinor, hsub, Matrix.det_mul, hMdet, one_mul]; rfl
  simp only [dfHusainZ, hm1, hm2]

/-- Shear `gShear (diag(s, 0, 0, 0))` lies in `SL₂(0, 4)` and preserves `dfHusainZ` identically. -/
private theorem gShear0_mem_stab_dfHusainZ (s : K) :
    InSpStab (dfHusainZ (K := K))
      (gShear (Matrix.diagonal ![s, 0, 0, 0]) (Matrix.isSymm_diagonal _)) := by
  refine ⟨1, one_ne_zero, fun L _ ↦ ?_⟩
  rw [one_mul]
  let gS := gShear (Matrix.diagonal ![s, 0, 0, 0]) (Matrix.isSymm_diagonal _)
  change dfHusainZ (gS.val * L) = dfHusainZ L
  have hrow : ∀ r : Fin 8,
      (gS.val * L) (rowIdx r) =
        if r = 0 then L (rowIdx 0) + s • L (rowIdx 4) else L (rowIdx r) := by
    intro r; ext j
    fin_cases r <;>
      simp [gS, gShear, rowIdx, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four,
        Matrix.one_apply]
  have hm1 : frameMinor ![0, 4, 2, 3] (gS.val * L) = frameMinor ![0, 4, 2, 3] L := by
    have hsub : ((gS.val * L).submatrix (fun i ↦ rowIdx (![0, 4, 2, 3] i)) id) =
        (!![1, s, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Mat4 K) *
          (L.submatrix (fun i ↦ rowIdx (![0, 4, 2, 3] i)) id) := by
      ext i j; fin_cases i
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 0) j
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 4) j
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 2) j
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 3) j
    rw [frameMinor, hsub, Matrix.det_mul,
      show (!![1, s, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Mat4 K).det = 1 by
        simp [det_fin_four], one_mul]; rfl
  have hm2 : frameMinor ![0, 1, 4, 5] (gS.val * L) = frameMinor ![0, 1, 4, 5] L := by
    have hsub : ((gS.val * L).submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id) =
        (!![1, 0, s, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Mat4 K) *
          (L.submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id) := by
      ext i j; fin_cases i
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 0) j
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 1) j
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 4) j
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 5) j
    rw [frameMinor, hsub, Matrix.det_mul,
      show (!![1, 0, s, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Mat4 K).det = 1 by
        simp [det_fin_four], one_mul]; rfl
  simp only [dfHusainZ, hm1, hm2]

/-- Congruence `gCongr (block4 !![c, 0; 0, 1] 0 0 Q)` with `c ≠ 0, det Q = 1` preserves `dfHusainZ`. -/
private theorem gCongr_dfHusainZ_mem_stab {c : K} (hc : c ≠ 0) (Q : Mat2 K) (hQ : Q.det = 1) :
    let A := block4 !![c, 0; 0, 1] 0 0 Q
    ∃ hA : IsUnit A.det, InSpStab (dfHusainZ (K := K)) (gCongr A hA) := by
  intro A
  have hAdet : A.det = c := by
    have : A.det = c * Q.det := by simp [A, block4, det_fin_four, Matrix.det_fin_two]
    rw [this, hQ, mul_one]
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (by rw [hAdet]; exact hc)
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.mpr (by rw [hQ]; exact one_ne_zero)
  have hQinv : Q⁻¹ = !![Q 1 1, -Q 0 1; -Q 1 0, Q 0 0] := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.det_fin_two] at hQ
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_two]; first | linear_combination hQ | ring)
  have hAinv : A⁻¹ = block4 !![c⁻¹, 0; 0, 1] 0 0 Q⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [show A = block4 !![c, 0; 0, 1] 0 0 Q from rfl, block4_mul_diag,
      Matrix.mul_nonsing_inv Q hQu]
    have hdiag : (!![c, 0; 0, 1] : Mat2 K) * !![c⁻¹, 0; 0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hc]
    rw [hdiag, block4_one]
  refine ⟨hA, 1, one_ne_zero, fun L hL ↦ ?_⟩
  rw [one_mul]
  have hpl : IsPluckerForm (spPullback (gCongr A hA) dfHusainZ) := isPluckerForm_dfHusainZ.pullback _
  refine (IsPluckerForm.eq_on_lagrangian_of_eq_on_symm hpl isPluckerForm_dfHusainZ
    fun U hU ↦ ?_) L hL
  rw [spPullback_gCongr_graphFrame isPluckerForm_dfHusainZ A hA U, hAdet]
  have hUs : (A⁻¹.transpose * U * A⁻¹).IsSymm := by
    show (A⁻¹.transpose * U * A⁻¹).transpose = _
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hU.eq, Matrix.mul_assoc]
  rw [dfHusainZ_graphFrame hUs, dfHusainZ_graphFrame hU, hAinv, hQinv]
  have h01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
  rw [Matrix.det_fin_two] at hQ
  simp only [block4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Fin.zero_eta, Fin.mk_one,
    Matrix.zero_apply, zero_mul, mul_zero, add_zero, zero_add, h01]
  field_simp [hc]
  linear_combination (U 0 2 * U 1 3 - U 0 3 * U 1 2) * hQ

/-- Block translation `gTranslate (block4 (diag(t0, t1)) 0 0 T₂)` preserves `dfHusainZ` identically. -/
private theorem gTranslate_dfHusainZ_mem_stab (t0 t1 : K) (T₂ : Mat2 K) (hT₂ : T₂.IsSymm) :
    let T := block4 !![t0, 0; 0, t1] 0 0 T₂
    ∃ hT : T.IsSymm, InSpStab (dfHusainZ (K := K)) (gTranslate T hT) := by
  intro T
  have hT : T.IsSymm := by
    have h2 : T₂ 1 0 = T₂ 0 1 := congrFun (congrFun hT₂ 0) 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, block4, h2]
  refine ⟨hT, 1, one_ne_zero, fun L hL ↦ ?_⟩
  rw [one_mul]
  have hpl : IsPluckerForm (spPullback (gTranslate T hT) dfHusainZ) := isPluckerForm_dfHusainZ.pullback _
  refine (IsPluckerForm.eq_on_lagrangian_of_eq_on_symm hpl isPluckerForm_dfHusainZ
    fun U hU ↦ ?_) L hL
  rw [spPullback, gTranslate_mul_graphFrame, dfHusainZ_graphFrame (hU.add hT), dfHusainZ_graphFrame hU]
  simp [T, block4]

/-- Reference symmetric matrix for `dfHusainZ`: `u₀₁ = -1, u₀₂ = 1, u₁₃ = 1`. -/
def dfHusainZRefMat : Mat4 K := !![0, -1, 1, 0; -1, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

/-- Affine normalization for `dfHusainZ`: any nondegenerate point `L₂` in the standard affine chart
`det(L₂.toRows₁) ≠ 0` is moved to `graphFrame dfHusainZRefMat` by `Stab_{Sp(8, K)}(dfHusainZ)`. -/
private theorem dfHusainZ_affine_to_ref {L₂ : Frame4 K}
    (hnd₂ : IsNondegenPoint dfHusainZ L₂) (hdetX : (Matrix.toRows₁ L₂).det ≠ 0) :
    ∃ g : Matrix.symplecticGroup (Fin 4) K, InSpStab dfHusainZ g ∧
      ∃ A : Mat4 K, IsUnit A.det ∧ g.val * L₂ = graphFrame dfHusainZRefMat * A := by
  have hXu : IsUnit (Matrix.toRows₁ L₂).det := isUnit_iff_ne_zero.mpr hdetX
  obtain ⟨hU, hL₂⟩ := lagrangian_eq_graphFrame_mul hnd₂.1 hXu
  set U := Matrix.toRows₂ L₂ * (Matrix.toRows₁ L₂)⁻¹
  have ⟨hF_U, hdetG_U⟩ := symbolMat_det_ne_zero_in_chart isPluckerForm_dfHusainZ hnd₂ hU hXu
    (show (1 : Matrix.symplecticGroup (Fin 4) K).val * L₂ = graphFrame U * Matrix.toRows₁ L₂ by
      rw [OneMemClass.coe_one, Matrix.one_mul]; exact hL₂)
  simp only [inv_one, spPullback_one] at hF_U hdetG_U
  rw [dfHusainZ_graphFrame hU] at hF_U
  have hGeq : symbolMat (affineEval dfHusainZ) U =
      !![0, 1 / 2, U 1 3 / 2, -U 1 2 / 2;
         1 / 2, 0, -U 0 3 / 2, U 0 2 / 2;
         U 1 3 / 2, -U 0 3 / 2, 0, 0;
         -U 1 2 / 2, U 0 2 / 2, 0, 0] := by
    apply symbolMat_eq_of_deriv1 (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    intro H hH
    have hh01 : H 1 0 = H 0 1 := congrFun (congrFun hH 0) 1
    have hh02 : H 2 0 = H 0 2 := congrFun (congrFun hH 0) 2
    have hh03 : H 3 0 = H 0 3 := congrFun (congrFun hH 0) 3
    have hh12 : H 2 1 = H 1 2 := congrFun (congrFun hH 1) 2
    have hh13 : H 3 1 = H 1 3 := congrFun (congrFun hH 1) 3
    have hp : ∀ t : K, affineEval dfHusainZ (U + t • H) =
        (U 0 1 + U 0 2 * U 1 3 - U 0 3 * U 1 2)
        + (H 0 1 + U 1 3 * H 0 2 - U 1 2 * H 0 3 - U 0 3 * H 1 2 + U 0 2 * H 1 3) * t
        + (H 0 2 * H 1 3 - H 0 3 * H 1 2) * t ^ 2
        + 0 * t ^ 3 + 0 * t ^ 4 := fun t ↦ by
      rw [affineEval, dfHusainZ_graphFrame (hU.add (hH.smul t))]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [deriv1_eq_of_poly4 hp]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
      hh01, hh02, hh03, hh12, hh13]; ring
  have hBdet_ne : U 0 2 * U 1 3 - U 0 3 * U 1 2 ≠ 0 := by
    intro h0
    rw [hGeq, det_fin_four] at hdetG_U
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hdetG_U
    exact hdetG_U (by linear_combination (1 / 16 : K) * (U 0 2 * U 1 3 - U 0 3 * U 1 2) * h0)
  have hu01_ne : -U 0 1 ≠ 0 := by
    intro h0; exact hBdet_ne (by linear_combination hF_U + h0)
  have hu01_0 : U 0 1 ≠ 0 := fun h ↦ hu01_ne (by simp [h])
  let T₂ : Mat2 K := !![-U 2 2, -U 2 3; -U 2 3, -U 3 3]
  have hT₂ : T₂.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [T₂]
  obtain ⟨hT, hTstab⟩ := gTranslate_dfHusainZ_mem_stab (-U 0 0) (-U 1 1) T₂ hT₂
  set g_tr := gTranslate (block4 !![-U 0 0, 0; 0, -U 1 1] 0 0 T₂) hT
  set Q : Mat2 K := !![(-U 0 1)⁻¹ * U 0 2, (-U 0 1)⁻¹ * U 0 3; U 1 2, U 1 3]
  have hQdet : Q.det = 1 := by
    simp only [Q, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    field_simp [hu01_ne, hu01_0]; linear_combination -hF_U
  obtain ⟨hAc, hAc_stab⟩ := gCongr_dfHusainZ_mem_stab hu01_ne Q hQdet
  set A_c := block4 !![-U 0 1, 0; 0, 1] 0 0 Q
  set g_sc := gCongr A_c hAc
  have hU_tr : U + block4 !![-U 0 0, 0; 0, -U 1 1] 0 0 T₂ =
      !![0, U 0 1, U 0 2, U 0 3; U 0 1, 0, U 1 2, U 1 3; U 0 2, U 1 2, 0, 0; U 0 3, U 1 3, 0, 0] := by
    have h01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
    have h02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
    have h03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
    have h12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    have h13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
    have h23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
    ext i j; fin_cases i <;> fin_cases j <;> simp [block4, T₂, h01, h02, h03, h12, h13, h23]
  have hU_sc : A_c⁻¹.transpose *
      !![0, U 0 1, U 0 2, U 0 3; U 0 1, 0, U 1 2, U 1 3; U 0 2, U 1 2, 0, 0; U 0 3, U 1 3, 0, 0] *
      A_c⁻¹ = dfHusainZRefMat := by
    have hQinv : Q⁻¹ = !![U 1 3, -((-U 0 1)⁻¹ * U 0 3); -U 1 2, (-U 0 1)⁻¹ * U 0 2] := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [Q, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hu01_ne, hu01_0];
         first | ring1 | linear_combination -hF_U)
    have hAinv : A_c⁻¹ = block4 !![(-U 0 1)⁻¹, 0; 0, 1] 0 0 Q⁻¹ := by
      apply Matrix.inv_eq_right_inv
      have hQu : IsUnit Q.det := isUnit_iff_ne_zero.mpr (by rw [hQdet]; exact one_ne_zero)
      have hmulQ := Matrix.mul_nonsing_inv Q hQu
      have h00 : Q 0 0 * Q⁻¹ 0 0 + Q 0 1 * Q⁻¹ 1 0 = 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmulQ 0) 0
      have h01' : Q 0 0 * Q⁻¹ 0 1 + Q 0 1 * Q⁻¹ 1 1 = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmulQ 0) 1
      have h10' : Q 1 0 * Q⁻¹ 0 0 + Q 1 1 * Q⁻¹ 1 0 = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmulQ 1) 0
      have h11' : Q 1 0 * Q⁻¹ 0 1 + Q 1 1 * Q⁻¹ 1 1 = 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hmulQ 1) 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A_c, block4, Matrix.mul_apply, Fin.sum_univ_four, mul_inv_cancel₀ hu01_0,
          h00, h01', h10', h11']
    rw [hAinv, hQinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [block4, dfHusainZRefMat, Matrix.mul_apply, Fin.sum_univ_four,
        inv_mul_cancel₀ hu01_0, mul_inv_cancel₀ hu01_0]
    all_goals first
      | (left; ring1)
      | ring1
      | linear_combination hF_U
      | linear_combination -hF_U
      | (field_simp [hu01_ne, hu01_0]; first | linear_combination hF_U | linear_combination -hF_U)
  refine ⟨g_sc * g_tr, hAc_stab.mul hTstab,
    A_c * Matrix.toRows₁ L₂, by rw [Matrix.det_mul]; exact hAc.mul hXu, ?_⟩
  calc (g_sc * g_tr).val * L₂
      = g_sc.val * (g_tr.val * L₂) := by
          change (g_sc.val * g_tr.val) * L₂ = _; rw [Matrix.mul_assoc]
    _ = g_sc.val * (g_tr.val * (graphFrame U * Matrix.toRows₁ L₂)) := by conv_lhs => rw [hL₂]
    _ = g_sc.val * ((g_tr.val * graphFrame U) * Matrix.toRows₁ L₂) := by rw [Matrix.mul_assoc]
    _ = (g_sc.val * graphFrame (U + block4 !![-U 0 0, 0; 0, -U 1 1] 0 0 T₂)) * Matrix.toRows₁ L₂ := by
          rw [gTranslate_mul_graphFrame, Matrix.mul_assoc]
    _ = graphFrame dfHusainZRefMat * (A_c * Matrix.toRows₁ L₂) := by
          rw [hU_tr, gCongr_mul_graphFrame, hU_sc, Matrix.mul_assoc]

/-- **Transitivity for `dfHusainZ`:** `Stab_{Sp(8, K)}(dfHusainZ)` acts transitively on `X^{nd}`. -/
theorem dfHusainZ_transitive : IsSpTransitive (dfHusainZ (K := K)) := by
  apply isSpTransitive_of_basepoint (graphFrame dfHusainZRefMat)
  intro L hnd
  -- Step 1: get a partial Legendre chart `gPartialLeg S * L = graphFrame U₀ * A₀`
  obtain ⟨S, U₀, A₀, hU₀, hA₀, hchart₀, hU₀_S⟩ := exists_partialLeg_graphFrame hnd.1
  -- Split `S = S₁ ∪ S₂` with `S₁ ⊆ {0, 1}`, `S₂ ⊆ {2, 3}`, and apply `gPartialLeg S₁ ∈ Stab`
  let S₁ : Finset (Fin 4) := S.filter (fun i ↦ i = 0 ∨ i = 1)
  let S₂ : Finset (Fin 4) := S.filter (fun i ↦ i = 2 ∨ i = 3)
  have hg₁_stab : InSpStab (dfHusainZ (K := K)) (gPartialLeg S₁) :=
    gPartialLeg_sub01_mem_stab_dfHusainZ S₁ (fun i hi ↦ (Finset.mem_filter.mp hi).2)
  have hleg_fac : gPartialLeg (K := K) S = gPartialLeg S₂ * gPartialLeg S₁ := by
    apply Subtype.ext
    change Matrix.fromBlocks _ _ _ _ = Matrix.fromBlocks _ _ _ _ * Matrix.fromBlocks _ _ _ _
    rw [Matrix.fromBlocks_multiply]
    have hdisj : ∀ i : Fin 4, ¬(i ∈ S₂ ∧ i ∈ S₁) := fun i ⟨h2, h1⟩ ↦ by
      rcases (Finset.mem_filter.mp h2).2 with rfl | rfl <;>
        rcases (Finset.mem_filter.mp h1).2 with h | h <;> exact absurd h (by decide)
    have hunion : ∀ i : Fin 4, i ∈ S ↔ i ∈ S₁ ∨ i ∈ S₂ := fun i ↦ by
      simp only [S₁, S₂, Finset.mem_filter]; fin_cases i <;> tauto
    have hblk : ∀ (a b c d : Fin 4 → K),
        (∀ i : Fin 4, a i = b i * c i + d i) →
        Matrix.diagonal a = Matrix.diagonal b * Matrix.diagonal c + Matrix.diagonal d := by
      intro a b c d h; ext i j; by_cases hij : i = j
      · subst hij; simp [h i]
      · simp [hij]
    congr 1
    · ext i j; by_cases hij : i = j
      · subst hij; by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂
        · exact absurd ⟨h2, h1⟩ (hdisj i)
        · simp [hunion i, h1, h2]
        · simp [hunion i, h1, h2]
        · simp [hunion i, h1, h2]
      · simp [hij]
    · ext i j; by_cases hij : i = j
      · subst hij; by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂
        · exact absurd ⟨h2, h1⟩ (hdisj i)
        · simp [hunion i, h1, h2]
        · simp [hunion i, h1, h2]
        · simp [hunion i, h1, h2]
      · simp [hij]
    · ext i j; by_cases hij : i = j
      · subst hij; by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂
        · exact absurd ⟨h2, h1⟩ (hdisj i)
        · simp [hunion i, h1, h2]
        · simp [hunion i, h1, h2]
        · simp [hunion i, h1, h2]
      · simp [hij]
    · ext i j; by_cases hij : i = j
      · subst hij; by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂
        · exact absurd ⟨h2, h1⟩ (hdisj i)
        · simp [hunion i, h1, h2]
        · simp [hunion i, h1, h2]
        · simp [hunion i, h1, h2]
      · simp [hij]
  -- Reduce to `L₁ = gPartialLeg S₁ * L` with chart `gPartialLeg S₂ * L₁ = graphFrame U₀ * A₀`
  set L₁ := (gPartialLeg S₁).val * L
  have hnd₁ : IsNondegenPoint dfHusainZ L₁ :=
    isNondegenPoint_of_stab isPluckerForm_dfHusainZ hg₁_stab hnd
  have hchart₁ : (gPartialLeg S₂).val * L₁ = graphFrame U₀ * A₀ := by
    rw [← Matrix.mul_assoc]; change (gPartialLeg S₂ * gPartialLeg S₁).val * L = _
    rw [← hleg_fac]; exact hchart₀
  -- Step 2: move `L₁` into the affine chart `det(toRows₁ L₂) ≠ 0` via `g_aff ∈ Stab`
  have hex_aff : ∃ g_aff : Matrix.symplecticGroup (Fin 4) K, InSpStab dfHusainZ g_aff ∧
      (Matrix.toRows₁ (g_aff.val * L₁)).det ≠ 0 := by
    have hnot0 : (0 : Fin 4) ∉ S₂ := fun h ↦ by
      rcases (Finset.mem_filter.mp h).2 with h | h <;> exact absurd h (by decide)
    have hnot1 : (1 : Fin 4) ∉ S₂ := fun h ↦ by
      rcases (Finset.mem_filter.mp h).2 with h | h <;> exact absurd h (by decide)
    by_cases h2 : (2 : Fin 4) ∈ S₂ <;> by_cases h3 : (3 : Fin 4) ∈ S₂
    · -- S₂ = {2, 3}: impossible (`det G = f0^2 / 16 = 0`)
      exfalso
      have hS₂_eq : S₂ = {2, 3} := by
        ext i; fin_cases i <;> simp [hnot0, hnot1, h2, h3]
      rw [hS₂_eq] at hchart₁
      have ⟨hF0, hdetG⟩ := symbolMat_det_ne_zero_in_chart isPluckerForm_dfHusainZ hnd₁ hU₀ hA₀ hchart₁
      have h2S : (2 : Fin 4) ∈ S := (Finset.mem_filter.mp h2).1
      have h3S : (3 : Fin 4) ∈ S := (Finset.mem_filter.mp h3).1
      have hU22 : U₀ 2 2 = 0 := hU₀_S 2 h2S 2 h2S
      have hU23 : U₀ 2 3 = 0 := hU₀_S 2 h2S 3 h3S
      have hU33 : U₀ 3 3 = 0 := hU₀_S 3 h3S 3 h3S
      have hf23 : ∀ V : Mat4 K, V.IsSymm →
          spPullback (gPartialLeg ({2, 3} : Finset (Fin 4)))⁻¹ dfHusainZ (graphFrame V) =
            V 0 1 * V 2 2 * V 3 3 - V 0 1 * V 2 3 ^ 2 - V 0 2 * V 1 2 * V 3 3
            + V 0 2 * V 1 3 * V 2 3 + V 0 2 * V 1 3 + V 0 3 * V 1 2 * V 2 3
            - V 0 3 * V 1 2 - V 0 3 * V 1 3 * V 2 2 := by
        intro V hV
        have hV01 : V 1 0 = V 0 1 := congrFun (congrFun hV 0) 1
        have hV02 : V 2 0 = V 0 2 := congrFun (congrFun hV 0) 2
        have hV03 : V 3 0 = V 0 3 := congrFun (congrFun hV 0) 3
        have hV12 : V 2 1 = V 1 2 := congrFun (congrFun hV 1) 2
        have hV13 : V 3 1 = V 1 3 := congrFun (congrFun hV 1) 3
        have hV23 : V 3 2 = V 2 3 := congrFun (congrFun hV 2) 3
        have hinv : (gPartialLeg ({2, 3} : Finset (Fin 4)))⁻¹.val * graphFrame V =
            Matrix.fromRows
              !![1, 0, 0, 0; 0, 1, 0, 0; -V 0 2, -V 1 2, -V 2 2, -V 2 3; -V 0 3, -V 1 3, -V 2 3, -V 3 3]
              !![V 0 0, V 0 1, V 0 2, V 0 3; V 0 1, V 1 1, V 1 2, V 1 3; 0, 0, 1, 0; 0, 0, 0, 1] := by
          rw [gPartialLeg_inv_val, graphFrame, fromBlocks_mul_fromRows]
          congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.diagonal_mul, hV01, hV02, hV03, hV12, hV13, hV23])
        simp only [spPullback, hinv, dfHusainZ, frameMinor, det_fin_four, rowIdx]
        simp; ring
      have hfU : U₀ 0 2 * U₀ 1 3 - U₀ 0 3 * U₀ 1 2 = 0 := by
        rw [hf23 U₀ hU₀, hU22, hU23, hU33] at hF0; linear_combination hF0
      have hGeq : symbolMat (affineEval (spPullback (gPartialLeg ({2, 3} : Finset (Fin 4)))⁻¹ dfHusainZ)) U₀ =
          !![0, 0, U₀ 1 3 / 2, -U₀ 1 2 / 2;
             0, 0, -U₀ 0 3 / 2, U₀ 0 2 / 2;
             U₀ 1 3 / 2, -U₀ 0 3 / 2, -U₀ 0 3 * U₀ 1 3, (U₀ 0 2 * U₀ 1 3 + U₀ 0 3 * U₀ 1 2) / 2;
             -U₀ 1 2 / 2, U₀ 0 2 / 2, (U₀ 0 2 * U₀ 1 3 + U₀ 0 3 * U₀ 1 2) / 2, -U₀ 0 2 * U₀ 1 2] := by
        apply symbolMat_eq_of_deriv1 (by ext i j; fin_cases i <;> fin_cases j <;> simp)
        intro H hH
        have hh02 : H 2 0 = H 0 2 := congrFun (congrFun hH 0) 2
        have hh03 : H 3 0 = H 0 3 := congrFun (congrFun hH 0) 3
        have hh12 : H 2 1 = H 1 2 := congrFun (congrFun hH 1) 2
        have hh13 : H 3 1 = H 1 3 := congrFun (congrFun hH 1) 3
        have hh23 : H 3 2 = H 2 3 := congrFun (congrFun hH 2) 3
        have hp : ∀ t : K, affineEval (spPullback (gPartialLeg ({2, 3} : Finset (Fin 4)))⁻¹ dfHusainZ) (U₀ + t • H) =
            (U₀ 0 2 * U₀ 1 3 - U₀ 0 3 * U₀ 1 2)
            + (U₀ 1 3 * H 0 2 - U₀ 1 2 * H 0 3 - U₀ 0 3 * H 1 2 + U₀ 0 2 * H 1 3
              - U₀ 0 3 * U₀ 1 3 * H 2 2 + (U₀ 0 2 * U₀ 1 3 + U₀ 0 3 * U₀ 1 2) * H 2 3
              - U₀ 0 2 * U₀ 1 2 * H 3 3) * t
            + (U₀ 0 1 * H 2 2 * H 3 3 - U₀ 0 1 * H 2 3 ^ 2 - U₀ 0 2 * H 1 2 * H 3 3 - H 0 2 * U₀ 1 2 * H 3 3
              + U₀ 0 2 * H 1 3 * H 2 3 + H 0 2 * U₀ 1 3 * H 2 3 + H 0 2 * H 1 3
              + U₀ 0 3 * H 1 2 * H 2 3 + H 0 3 * U₀ 1 2 * H 2 3 - H 0 3 * H 1 2
              - U₀ 0 3 * H 1 3 * H 2 2 - H 0 3 * U₀ 1 3 * H 2 2) * t ^ 2
            + (H 0 1 * H 2 2 * H 3 3 - H 0 1 * H 2 3 ^ 2 - H 0 2 * H 1 2 * H 3 3
              + H 0 2 * H 1 3 * H 2 3 + H 0 3 * H 1 2 * H 2 3 - H 0 3 * H 1 3 * H 2 2) * t ^ 3
            + 0 * t ^ 4 := fun t ↦ by
          rw [affineEval, hf23 (U₀ + t • H) (hU₀.add (hH.smul t))]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hU22, hU23, hU33]; ring
        rw [deriv1_eq_of_poly4 hp]
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
          hh02, hh03, hh12, hh13, hh23]; ring
      rw [hGeq, det_fin_four] at hdetG
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hdetG
      exact hdetG (by linear_combination (1 / 16 : K) * (U₀ 0 2 * U₀ 1 3 - U₀ 0 3 * U₀ 1 2) * hfU)
    · -- S₂ = {2}: `u₀₂ ≠ 0`, shear `gShear (diag(1,0,0,0))` moves to `det(toRows₁) ≠ 0`!
      have hS₂_eq : S₂ = {2} := by
        ext i; fin_cases i <;> simp [hnot0, hnot1, h2, h3]
      rw [hS₂_eq] at hchart₁
      have ⟨hF0, hdetG⟩ := symbolMat_det_ne_zero_in_chart isPluckerForm_dfHusainZ hnd₁ hU₀ hA₀ hchart₁
      have h2S : (2 : Fin 4) ∈ S := (Finset.mem_filter.mp h2).1
      have hU22 : U₀ 2 2 = 0 := hU₀_S 2 h2S 2 h2S
      have hf2 : ∀ V : Mat4 K, V.IsSymm →
          spPullback (gPartialLeg ({2} : Finset (Fin 4)))⁻¹ dfHusainZ (graphFrame V) =
            -V 0 1 * V 2 2 + V 0 2 * V 1 3 - V 0 3 * V 1 2 + V 0 2 * V 1 2 := by
        intro V hV
        have hV01 : V 1 0 = V 0 1 := congrFun (congrFun hV 0) 1
        have hV02 : V 2 0 = V 0 2 := congrFun (congrFun hV 0) 2
        have hV03 : V 3 0 = V 0 3 := congrFun (congrFun hV 0) 3
        have hV12 : V 2 1 = V 1 2 := congrFun (congrFun hV 1) 2
        have hV13 : V 3 1 = V 1 3 := congrFun (congrFun hV 1) 3
        have hV23 : V 3 2 = V 2 3 := congrFun (congrFun hV 2) 3
        have hinv : (gPartialLeg ({2} : Finset (Fin 4)))⁻¹.val * graphFrame V =
            Matrix.fromRows
              !![1, 0, 0, 0; 0, 1, 0, 0; -V 0 2, -V 1 2, -V 2 2, -V 2 3; 0, 0, 0, 1]
              !![V 0 0, V 0 1, V 0 2, V 0 3; V 0 1, V 1 1, V 1 2, V 1 3;
                 0, 0, 1, 0; V 0 3, V 1 3, V 2 3, V 3 3] := by
          rw [gPartialLeg_inv_val, graphFrame, fromBlocks_mul_fromRows]
          congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.diagonal_mul, hV01, hV02, hV03, hV12, hV13, hV23])
        simp only [spPullback, hinv, dfHusainZ, frameMinor, det_fin_four, rowIdx]
        simp; ring
      have hU02_ne : U₀ 0 2 ≠ 0 := by
        intro h02
        have hGeq : symbolMat (affineEval (spPullback (gPartialLeg ({2} : Finset (Fin 4)))⁻¹ dfHusainZ)) U₀ =
            !![0, 0, (U₀ 1 3 + U₀ 1 2) / 2, -U₀ 1 2 / 2;
               0, 0, -U₀ 0 3 / 2, 0;
               (U₀ 1 3 + U₀ 1 2) / 2, -U₀ 0 3 / 2, -U₀ 0 1, 0;
               -U₀ 1 2 / 2, 0, 0, 0] := by
          apply symbolMat_eq_of_deriv1 (by ext i j; fin_cases i <;> fin_cases j <;> simp)
          intro H hH
          have hh02 : H 2 0 = H 0 2 := congrFun (congrFun hH 0) 2
          have hh03 : H 3 0 = H 0 3 := congrFun (congrFun hH 0) 3
          have hh12 : H 2 1 = H 1 2 := congrFun (congrFun hH 1) 2
          have hh13 : H 3 1 = H 1 3 := congrFun (congrFun hH 1) 3
          have hp : ∀ t : K, affineEval (spPullback (gPartialLeg ({2} : Finset (Fin 4)))⁻¹ dfHusainZ) (U₀ + t • H) =
              (-U₀ 0 3 * U₀ 1 2)
              + ((U₀ 1 3 + U₀ 1 2) * H 0 2 - U₀ 1 2 * H 0 3 - U₀ 0 3 * H 1 2 - U₀ 0 1 * H 2 2) * t
              + (-H 0 1 * H 2 2 + H 0 2 * H 1 3 - H 0 3 * H 1 2 + H 0 2 * H 1 2) * t ^ 2
              + 0 * t ^ 3 + 0 * t ^ 4 := fun t ↦ by
            rw [affineEval, hf2 (U₀ + t • H) (hU₀.add (hH.smul t))]
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hU22, h02]; ring
          rw [deriv1_eq_of_poly4 hp]
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
            hh02, hh03, hh12, hh13]; ring
        have hF0' : U₀ 0 3 * U₀ 1 2 = 0 := by
          rw [hf2 U₀ hU₀, hU22, h02] at hF0; linear_combination -hF0
        rw [hGeq, det_fin_four] at hdetG
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hdetG
        exact hdetG (by linear_combination (1 / 16 : K) * (U₀ 0 3 * U₀ 1 2) * hF0')
      refine ⟨gShear (Matrix.diagonal ![(1 : K), 0, 0, 0]) (Matrix.isSymm_diagonal _),
        gShear0_mem_stab_dfHusainZ 1, ?_⟩
      have hL₁_eq : L₁ = (gPartialLeg ({2} : Finset (Fin 4)))⁻¹.val * graphFrame U₀ * A₀ := by
        calc L₁ = ((gPartialLeg ({2} : Finset (Fin 4)))⁻¹ * gPartialLeg ({2} : Finset (Fin 4))).val * L₁ := by
              rw [inv_mul_cancel]; simp
          _ = (gPartialLeg ({2} : Finset (Fin 4)))⁻¹.val * ((gPartialLeg ({2} : Finset (Fin 4))).val * L₁) := by
              change ((gPartialLeg ({2} : Finset (Fin 4)))⁻¹.val * (gPartialLeg ({2} : Finset (Fin 4))).val) * L₁ = _
              rw [Matrix.mul_assoc]
          _ = _ := by rw [hchart₁, Matrix.mul_assoc]
      have hmul : (gShear (Matrix.diagonal ![(1 : K), 0, 0, 0]) (Matrix.isSymm_diagonal _)).val * L₁ =
          (((gShear (Matrix.diagonal ![(1 : K), 0, 0, 0]) (Matrix.isSymm_diagonal _)).val *
            ((gPartialLeg ({2} : Finset (Fin 4)))⁻¹.val * graphFrame U₀)) : Frame4 K) * A₀ := by
        rw [hL₁_eq, ← Matrix.mul_assoc]
      have htop : Matrix.toRows₁ ((gShear (Matrix.diagonal ![(1 : K), 0, 0, 0]) (Matrix.isSymm_diagonal _)).val * L₁) =
          !![1 + U₀ 0 0, U₀ 0 1, U₀ 0 2, U₀ 0 3;
             0, 1, 0, 0;
             -U₀ 0 2, -U₀ 1 2, 0, -U₀ 2 3;
             0, 0, 0, 1] * A₀ := by
        have h01 : U₀ 1 0 = U₀ 0 1 := congrFun (congrFun hU₀ 0) 1
        have h02 : U₀ 2 0 = U₀ 0 2 := congrFun (congrFun hU₀ 0) 2
        have h03 : U₀ 3 0 = U₀ 0 3 := congrFun (congrFun hU₀ 0) 3
        have h12 : U₀ 2 1 = U₀ 1 2 := congrFun (congrFun hU₀ 1) 2
        have h13 : U₀ 3 1 = U₀ 1 3 := congrFun (congrFun hU₀ 1) 3
        have h23 : U₀ 3 2 = U₀ 2 3 := congrFun (congrFun hU₀ 2) 3
        have hinv : (gPartialLeg ({2} : Finset (Fin 4)))⁻¹.val * graphFrame U₀ =
            Matrix.fromRows
              !![1, 0, 0, 0; 0, 1, 0, 0; -U₀ 0 2, -U₀ 1 2, 0, -U₀ 2 3; 0, 0, 0, 1]
              !![U₀ 0 0, U₀ 0 1, U₀ 0 2, U₀ 0 3; U₀ 0 1, U₀ 1 1, U₀ 1 2, U₀ 1 3;
                 0, 0, 1, 0; U₀ 0 3, U₀ 1 3, U₀ 2 3, U₀ 3 3] := by
          rw [gPartialLeg_inv_val, graphFrame, fromBlocks_mul_fromRows]
          congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.diagonal_mul, h01, h02, h03, h12, h13, h23, hU22])
        rw [hmul, hinv]
        have hsh : (gShear (Matrix.diagonal ![(1 : K), 0, 0, 0]) (Matrix.isSymm_diagonal _)).val *
            Matrix.fromRows
              !![1, 0, 0, 0; 0, 1, 0, 0; -U₀ 0 2, -U₀ 1 2, 0, -U₀ 2 3; 0, 0, 0, 1]
              !![U₀ 0 0, U₀ 0 1, U₀ 0 2, U₀ 0 3; U₀ 0 1, U₀ 1 1, U₀ 1 2, U₀ 1 3;
                 0, 0, 1, 0; U₀ 0 3, U₀ 1 3, U₀ 2 3, U₀ 3 3] =
            Matrix.fromRows
              !![1 + U₀ 0 0, U₀ 0 1, U₀ 0 2, U₀ 0 3;
                 0, 1, 0, 0;
                 -U₀ 0 2, -U₀ 1 2, 0, -U₀ 2 3;
                 0, 0, 0, 1]
              !![U₀ 0 0, U₀ 0 1, U₀ 0 2, U₀ 0 3; U₀ 0 1, U₀ 1 1, U₀ 1 2, U₀ 1 3;
                 0, 0, 1, 0; U₀ 0 3, U₀ 1 3, U₀ 2 3, U₀ 3 3] := by
          rw [gShear, fromBlocks_mul_fromRows]; congr 1
          · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_mul]
          · simp
        rw [hsh, fromRows_mul, Matrix.toRows₁_fromRows]
      rw [htop, Matrix.det_mul]
      have hdet_mat : (!![1 + U₀ 0 0, U₀ 0 1, U₀ 0 2, U₀ 0 3;
                          0, 1, 0, 0;
                          -U₀ 0 2, -U₀ 1 2, 0, -U₀ 2 3;
                          0, 0, 0, 1] : Mat4 K).det = U₀ 0 2 ^ 2 := by
        simp [det_fin_four]; ring
      rw [hdet_mat]
      exact mul_ne_zero (pow_ne_zero 2 hU02_ne) hA₀.ne_zero
    · -- S₂ = {3}: `u₀₃ ≠ 0`, shear `gShear (diag(1,0,0,0))` moves to `det(toRows₁) ≠ 0`!
      have hS₂_eq : S₂ = {3} := by
        ext i; fin_cases i <;> simp [hnot0, hnot1, h2, h3]
      rw [hS₂_eq] at hchart₁
      have ⟨hF0, hdetG⟩ := symbolMat_det_ne_zero_in_chart isPluckerForm_dfHusainZ hnd₁ hU₀ hA₀ hchart₁
      have h3S : (3 : Fin 4) ∈ S := (Finset.mem_filter.mp h3).1
      have hU33 : U₀ 3 3 = 0 := hU₀_S 3 h3S 3 h3S
      have hf3 : ∀ V : Mat4 K, V.IsSymm →
          spPullback (gPartialLeg ({3} : Finset (Fin 4)))⁻¹ dfHusainZ (graphFrame V) =
            -V 0 1 * V 3 3 + V 0 2 * V 1 3 - V 0 3 * V 1 2 + V 0 3 * V 1 3 := by
        intro V hV
        have hV01 : V 1 0 = V 0 1 := congrFun (congrFun hV 0) 1
        have hV02 : V 2 0 = V 0 2 := congrFun (congrFun hV 0) 2
        have hV03 : V 3 0 = V 0 3 := congrFun (congrFun hV 0) 3
        have hV12 : V 2 1 = V 1 2 := congrFun (congrFun hV 1) 2
        have hV13 : V 3 1 = V 1 3 := congrFun (congrFun hV 1) 3
        have hV23 : V 3 2 = V 2 3 := congrFun (congrFun hV 2) 3
        have hinv : (gPartialLeg ({3} : Finset (Fin 4)))⁻¹.val * graphFrame V =
            Matrix.fromRows
              !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; -V 0 3, -V 1 3, -V 2 3, -V 3 3]
              !![V 0 0, V 0 1, V 0 2, V 0 3; V 0 1, V 1 1, V 1 2, V 1 3;
                 V 0 2, V 1 2, V 2 2, V 2 3; 0, 0, 0, 1] := by
          rw [gPartialLeg_inv_val, graphFrame, fromBlocks_mul_fromRows]
          congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.diagonal_mul, hV01, hV02, hV03, hV12, hV13, hV23])
        simp only [spPullback, hinv, dfHusainZ, frameMinor, det_fin_four, rowIdx]
        simp; ring
      have hU03_ne : U₀ 0 3 ≠ 0 := by
        intro h03
        have hGeq : symbolMat (affineEval (spPullback (gPartialLeg ({3} : Finset (Fin 4)))⁻¹ dfHusainZ)) U₀ =
            !![0, 0, U₀ 1 3 / 2, (U₀ 1 3 - U₀ 1 2) / 2;
               0, 0, 0, U₀ 0 2 / 2;
               U₀ 1 3 / 2, 0, 0, 0;
               (U₀ 1 3 - U₀ 1 2) / 2, U₀ 0 2 / 2, 0, -U₀ 0 1] := by
          apply symbolMat_eq_of_deriv1 (by ext i j; fin_cases i <;> fin_cases j <;> simp)
          intro H hH
          have hh02 : H 2 0 = H 0 2 := congrFun (congrFun hH 0) 2
          have hh03 : H 3 0 = H 0 3 := congrFun (congrFun hH 0) 3
          have hh12 : H 2 1 = H 1 2 := congrFun (congrFun hH 1) 2
          have hh13 : H 3 1 = H 1 3 := congrFun (congrFun hH 1) 3
          have hp : ∀ t : K, affineEval (spPullback (gPartialLeg ({3} : Finset (Fin 4)))⁻¹ dfHusainZ) (U₀ + t • H) =
              (U₀ 0 2 * U₀ 1 3)
              + (U₀ 1 3 * H 0 2 + (U₀ 1 3 - U₀ 1 2) * H 0 3 + U₀ 0 2 * H 1 3 - U₀ 0 1 * H 3 3) * t
              + (-H 0 1 * H 3 3 + H 0 2 * H 1 3 - H 0 3 * H 1 2 + H 0 3 * H 1 3) * t ^ 2
              + 0 * t ^ 3 + 0 * t ^ 4 := fun t ↦ by
            rw [affineEval, hf3 (U₀ + t • H) (hU₀.add (hH.smul t))]
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hU33, h03]; ring
          rw [deriv1_eq_of_poly4 hp]
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
            hh02, hh03, hh12, hh13]; ring
        have hF0' : U₀ 0 2 * U₀ 1 3 = 0 := by
          rw [hf3 U₀ hU₀, hU33, h03] at hF0; linear_combination hF0
        rw [hGeq, det_fin_four] at hdetG
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hdetG
        exact hdetG (by linear_combination (1 / 16 : K) * (U₀ 0 2 * U₀ 1 3) * hF0')
      refine ⟨gShear (Matrix.diagonal ![(1 : K), 0, 0, 0]) (Matrix.isSymm_diagonal _),
        gShear0_mem_stab_dfHusainZ 1, ?_⟩
      have hL₁_eq : L₁ = (gPartialLeg ({3} : Finset (Fin 4)))⁻¹.val * graphFrame U₀ * A₀ := by
        calc L₁ = ((gPartialLeg ({3} : Finset (Fin 4)))⁻¹ * gPartialLeg ({3} : Finset (Fin 4))).val * L₁ := by
              rw [inv_mul_cancel]; simp
          _ = (gPartialLeg ({3} : Finset (Fin 4)))⁻¹.val * ((gPartialLeg ({3} : Finset (Fin 4))).val * L₁) := by
              change ((gPartialLeg ({3} : Finset (Fin 4)))⁻¹.val * (gPartialLeg ({3} : Finset (Fin 4))).val) * L₁ = _
              rw [Matrix.mul_assoc]
          _ = _ := by rw [hchart₁, Matrix.mul_assoc]
      have hmul : (gShear (Matrix.diagonal ![(1 : K), 0, 0, 0]) (Matrix.isSymm_diagonal _)).val * L₁ =
          (((gShear (Matrix.diagonal ![(1 : K), 0, 0, 0]) (Matrix.isSymm_diagonal _)).val *
            ((gPartialLeg ({3} : Finset (Fin 4)))⁻¹.val * graphFrame U₀)) : Frame4 K) * A₀ := by
        rw [hL₁_eq, ← Matrix.mul_assoc]
      have htop : Matrix.toRows₁ ((gShear (Matrix.diagonal ![(1 : K), 0, 0, 0]) (Matrix.isSymm_diagonal _)).val * L₁) =
          !![1 + U₀ 0 0, U₀ 0 1, U₀ 0 2, U₀ 0 3;
             0, 1, 0, 0;
             0, 0, 1, 0;
             -U₀ 0 3, -U₀ 1 3, -U₀ 2 3, 0] * A₀ := by
        have h01 : U₀ 1 0 = U₀ 0 1 := congrFun (congrFun hU₀ 0) 1
        have h02 : U₀ 2 0 = U₀ 0 2 := congrFun (congrFun hU₀ 0) 2
        have h03 : U₀ 3 0 = U₀ 0 3 := congrFun (congrFun hU₀ 0) 3
        have h12 : U₀ 2 1 = U₀ 1 2 := congrFun (congrFun hU₀ 1) 2
        have h13 : U₀ 3 1 = U₀ 1 3 := congrFun (congrFun hU₀ 1) 3
        have h23 : U₀ 3 2 = U₀ 2 3 := congrFun (congrFun hU₀ 2) 3
        have hinv : (gPartialLeg ({3} : Finset (Fin 4)))⁻¹.val * graphFrame U₀ =
            Matrix.fromRows
              !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; -U₀ 0 3, -U₀ 1 3, -U₀ 2 3, 0]
              !![U₀ 0 0, U₀ 0 1, U₀ 0 2, U₀ 0 3; U₀ 0 1, U₀ 1 1, U₀ 1 2, U₀ 1 3;
                 U₀ 0 2, U₀ 1 2, U₀ 2 2, U₀ 2 3; 0, 0, 0, 1] := by
          rw [gPartialLeg_inv_val, graphFrame, fromBlocks_mul_fromRows]
          congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.diagonal_mul, h01, h02, h03, h12, h13, h23, hU33])
        rw [hmul, hinv]
        have hsh : (gShear (Matrix.diagonal ![(1 : K), 0, 0, 0]) (Matrix.isSymm_diagonal _)).val *
            Matrix.fromRows
              !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; -U₀ 0 3, -U₀ 1 3, -U₀ 2 3, 0]
              !![U₀ 0 0, U₀ 0 1, U₀ 0 2, U₀ 0 3; U₀ 0 1, U₀ 1 1, U₀ 1 2, U₀ 1 3;
                 U₀ 0 2, U₀ 1 2, U₀ 2 2, U₀ 2 3; 0, 0, 0, 1] =
            Matrix.fromRows
              !![1 + U₀ 0 0, U₀ 0 1, U₀ 0 2, U₀ 0 3;
                 0, 1, 0, 0;
                 0, 0, 1, 0;
                 -U₀ 0 3, -U₀ 1 3, -U₀ 2 3, 0]
              !![U₀ 0 0, U₀ 0 1, U₀ 0 2, U₀ 0 3; U₀ 0 1, U₀ 1 1, U₀ 1 2, U₀ 1 3;
                 U₀ 0 2, U₀ 1 2, U₀ 2 2, U₀ 2 3; 0, 0, 0, 1] := by
          rw [gShear, fromBlocks_mul_fromRows]; congr 1
          · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_mul]
          · simp
        rw [hsh, fromRows_mul, Matrix.toRows₁_fromRows]
      rw [htop, Matrix.det_mul]
      have hdet_mat : (!![1 + U₀ 0 0, U₀ 0 1, U₀ 0 2, U₀ 0 3;
                          0, 1, 0, 0;
                          0, 0, 1, 0;
                          -U₀ 0 3, -U₀ 1 3, -U₀ 2 3, 0] : Mat4 K).det = U₀ 0 3 ^ 2 := by
        simp [det_fin_four]; ring
      rw [hdet_mat]
      exact mul_ne_zero (pow_ne_zero 2 hU03_ne) hA₀.ne_zero
    · -- S₂ = ∅: already in the affine chart!
      have hS₂_eq : S₂ = ∅ := by
        ext i; fin_cases i <;> simp [hnot0, hnot1, h2, h3]
      have hleg_one : gPartialLeg (K := K) ∅ = 1 := by
        apply Subtype.ext
        change Matrix.fromBlocks _ _ _ _ = 1
        have hD : (Matrix.diagonal fun i : Fin 4 ↦ if i ∈ (∅ : Finset (Fin 4)) then (0 : K) else 1) = 1 := by
          ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
        have hE : (Matrix.diagonal fun i : Fin 4 ↦ if i ∈ (∅ : Finset (Fin 4)) then (1 : K) else 0) = 0 := by
          ext i j; simp
        rw [hD, hE, neg_zero]; exact Matrix.fromBlocks_one
      rw [hS₂_eq, hleg_one] at hchart₁
      simp only [OneMemClass.coe_one, Matrix.one_mul] at hchart₁
      refine ⟨1, InSpStab.one _, ?_⟩
      simp only [OneMemClass.coe_one, Matrix.one_mul, hchart₁, graphFrame, fromRows_mul,
        Matrix.toRows₁_fromRows, Matrix.one_mul]
      exact hA₀.ne_zero
  -- Step 3: affine normalization `L₂ = g_aff * L₁ = graphFrame U * A` → `graphFrame dfHusainZRefMat`
  obtain ⟨g_aff, hg_aff_stab, hdetX⟩ := hex_aff
  set L₂ := g_aff.val * L₁
  have hnd₂ : IsNondegenPoint dfHusainZ L₂ :=
    isNondegenPoint_of_stab isPluckerForm_dfHusainZ hg_aff_stab hnd₁
  obtain ⟨g_ref, hg_ref_stab, A_ref, hA_ref, hL_ref⟩ := dfHusainZ_affine_to_ref hnd₂ hdetX
  refine ⟨g_ref * g_aff * gPartialLeg S₁,
    (hg_ref_stab.mul hg_aff_stab).mul hg₁_stab, A_ref, hA_ref, ?_⟩
  have hstep : (g_ref * g_aff * gPartialLeg S₁).val * L = g_ref.val * L₂ := by
    change ((g_ref.val * g_aff.val) * (gPartialLeg S₁).val) * L =
      g_ref.val * (g_aff.val * ((gPartialLeg S₁).val * L))
    simp only [Matrix.mul_assoc]
  rw [hstep, hL_ref]

/-- **Transitivity for Husain (5):** `Stab_{Sp(8, K)}(dfHusain)` acts transitively on `X^{nd}`. -/
theorem dfHusain_transitive [IsAlgClosed K] : IsSpTransitive (dfHusain (K := K)) :=
  isSpTransitive_of_spEquiv spEquiv_dfHusain_dfHusainZ dfHusainZ_transitive

end Husain

/-! ## 2. Modified heavenly equation (`dfModifiedHeavenly`): global transitivity -/

section ModifiedHeavenly

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem dfModifiedHeavenly_graphFrame {V : Mat4 K} (hV : V.IsSymm) :
    dfModifiedHeavenly (graphFrame V) = V 0 2 - V 0 1 * V 3 3 + V 0 3 * V 1 3 := by
  have h13 : V 3 1 = V 1 3 := congrFun (congrFun hV 1) 3
  simp [dfModifiedHeavenly, frameMinor, det_fin_four, graphFrame, rowIdx, h13]; ring

/-- `gPartialLeg {0}` lies in `SL₂(0, 4)` and preserves `dfModifiedHeavenly` identically. -/
private theorem gPartialLeg0_mem_stab_dfMod :
    InSpStab (dfModifiedHeavenly (K := K)) (gPartialLeg ({0} : Finset (Fin 4))) := by
  refine ⟨1, one_ne_zero, fun L _ ↦ ?_⟩
  rw [one_mul]
  change dfModifiedHeavenly ((gPartialLeg ({0} : Finset (Fin 4))).val * L) = dfModifiedHeavenly L
  have hrow : ∀ r : Fin 8,
      ((gPartialLeg (K := K) ({0} : Finset (Fin 4))).val * L) (rowIdx r) =
        if r = 0 then L (rowIdx 4) else if r = 4 then -L (rowIdx 0) else L (rowIdx r) := by
    intro r; ext j
    fin_cases r <;>
      simp [gPartialLeg, rowIdx, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four]
  have hm1 : frameMinor ![0, 1, 4, 3] ((gPartialLeg ({0} : Finset (Fin 4))).val * L) =
      frameMinor ![0, 1, 4, 3] L := by
    have hsub : (((gPartialLeg ({0} : Finset (Fin 4))).val * L).submatrix
        (fun i ↦ rowIdx (![0, 1, 4, 3] i)) id) =
        (!![0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1] : Mat4 K) *
          (L.submatrix (fun i ↦ rowIdx (![0, 1, 4, 3] i)) id) := by
      ext i j; fin_cases i
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 0) j
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 1) j
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 4) j
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 3) j
    rw [frameMinor, hsub, Matrix.det_mul,
      show (!![0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1] : Mat4 K).det = 1 by
        simp [det_fin_four], one_mul]; rfl
  have hm2 : frameMinor ![0, 4, 2, 7] ((gPartialLeg ({0} : Finset (Fin 4))).val * L) =
      frameMinor ![0, 4, 2, 7] L := by
    have hsub : (((gPartialLeg ({0} : Finset (Fin 4))).val * L).submatrix
        (fun i ↦ rowIdx (![0, 4, 2, 7] i)) id) =
        (!![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Mat4 K) *
          (L.submatrix (fun i ↦ rowIdx (![0, 4, 2, 7] i)) id) := by
      ext i j; fin_cases i
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 0) j
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 4) j
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 2) j
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 7) j
    rw [frameMinor, hsub, Matrix.det_mul,
      show (!![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Mat4 K).det = 1 by
        simp [det_fin_four], one_mul]; rfl
  simp only [dfModifiedHeavenly, hm1, hm2]

/-- `gShear (diag(s, 0, 0, 0))` lies in `SL₂(0, 4)` and preserves `dfModifiedHeavenly` identically. -/
private theorem gShear0_mem_stab_dfMod (s : K) :
    InSpStab (dfModifiedHeavenly (K := K))
      (gShear (Matrix.diagonal ![s, 0, 0, 0]) (Matrix.isSymm_diagonal _)) := by
  refine ⟨1, one_ne_zero, fun L _ ↦ ?_⟩
  rw [one_mul]
  let gS := gShear (Matrix.diagonal ![s, 0, 0, 0]) (Matrix.isSymm_diagonal _)
  change dfModifiedHeavenly (gS.val * L) = dfModifiedHeavenly L
  have hrow : ∀ r : Fin 8,
      (gS.val * L) (rowIdx r) =
        if r = 0 then L (rowIdx 0) + s • L (rowIdx 4) else L (rowIdx r) := by
    intro r; ext j
    fin_cases r <;>
      simp [gS, gShear, rowIdx, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four,
        Matrix.one_apply]
  have hm1 : frameMinor ![0, 1, 4, 3] (gS.val * L) = frameMinor ![0, 1, 4, 3] L := by
    have hsub : ((gS.val * L).submatrix (fun i ↦ rowIdx (![0, 1, 4, 3] i)) id) =
        (!![1, 0, s, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Mat4 K) *
          (L.submatrix (fun i ↦ rowIdx (![0, 1, 4, 3] i)) id) := by
      ext i j; fin_cases i
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 0) j
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 1) j
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 4) j
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 3) j
    rw [frameMinor, hsub, Matrix.det_mul,
      show (!![1, 0, s, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Mat4 K).det = 1 by
        simp [det_fin_four], one_mul]; rfl
  have hm2 : frameMinor ![0, 4, 2, 7] (gS.val * L) = frameMinor ![0, 4, 2, 7] L := by
    have hsub : ((gS.val * L).submatrix (fun i ↦ rowIdx (![0, 4, 2, 7] i)) id) =
        (!![1, s, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Mat4 K) *
          (L.submatrix (fun i ↦ rowIdx (![0, 4, 2, 7] i)) id) := by
      ext i j; fin_cases i
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 0) j
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 4) j
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 2) j
      · simpa [Matrix.mul_apply, Fin.sum_univ_four] using congrFun (hrow 7) j
    rw [frameMinor, hsub, Matrix.det_mul,
      show (!![1, s, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Mat4 K).det = 1 by
        simp [det_fin_four], one_mul]; rfl
  simp only [dfModifiedHeavenly, hm1, hm2]

/-- Every chart `S ⊆ {1, 2, 3}` with `|S| ≥ 2` has vanishing symbol determinant for `dfModifiedHeavenly`. -/
private theorem dfMod_det_symbol_zero_of_ge2 {S : Finset (Fin 4)}
    (h0 : (0 : Fin 4) ∉ S) (hcard : (1 : Fin 4) ∈ S ∧ (2 : Fin 4) ∈ S ∨
      (1 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S ∨ (2 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S)
    {U : Mat4 K} (hU : U.IsSymm) (hU_S : ∀ i ∈ S, ∀ j ∈ S, U i j = 0)
    (hF0 : spPullback (gPartialLeg S)⁻¹ dfModifiedHeavenly (graphFrame U) = 0) :
    (symbolMat (affineEval (spPullback (gPartialLeg S)⁻¹ dfModifiedHeavenly)) U).det = 0 := by
  by_cases h1 : (1 : Fin 4) ∈ S <;> by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S
  · -- S = {1, 2, 3}: row 0 of `G` is identically zero
    have hSeq : S = {1, 2, 3} := by ext i; fin_cases i <;> simp [h0, h1, h2, h3]
    subst hSeq
    have h11 : U 1 1 = 0 := hU_S 1 (by decide) 1 (by decide)
    have h12 : U 1 2 = 0 := hU_S 1 (by decide) 2 (by decide)
    have h13 : U 1 3 = 0 := hU_S 1 (by decide) 3 (by decide)
    have h22 : U 2 2 = 0 := hU_S 2 (by decide) 2 (by decide)
    have h23 : U 2 3 = 0 := hU_S 2 (by decide) 3 (by decide)
    have h33 : U 3 3 = 0 := hU_S 3 (by decide) 3 (by decide)
    have hf : ∀ V : Mat4 K, V.IsSymm →
        spPullback (gPartialLeg ({1, 2, 3} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly (graphFrame V) =
          -V 0 1 * V 1 2 * V 3 3 + V 0 1 * V 1 3 * V 2 3 + V 0 1 * V 2 2
          + V 0 2 * V 1 1 * V 3 3 - V 0 2 * V 1 2 - V 0 2 * V 1 3 ^ 2
          - V 0 3 * V 1 1 * V 2 3 + V 0 3 * V 1 2 * V 1 3 := by
      intro V hV
      have hV01 : V 1 0 = V 0 1 := congrFun (congrFun hV 0) 1
      have hV02 : V 2 0 = V 0 2 := congrFun (congrFun hV 0) 2
      have hV03 : V 3 0 = V 0 3 := congrFun (congrFun hV 0) 3
      have hV12 : V 2 1 = V 1 2 := congrFun (congrFun hV 1) 2
      have hV13 : V 3 1 = V 1 3 := congrFun (congrFun hV 1) 3
      have hV23 : V 3 2 = V 2 3 := congrFun (congrFun hV 2) 3
      have hinv : (gPartialLeg ({1, 2, 3} : Finset (Fin 4)))⁻¹.val * graphFrame V =
          Matrix.fromRows
            !![1, 0, 0, 0; -V 0 1, -V 1 1, -V 1 2, -V 1 3; -V 0 2, -V 1 2, -V 2 2, -V 2 3; -V 0 3, -V 1 3, -V 2 3, -V 3 3]
            !![V 0 0, V 0 1, V 0 2, V 0 3; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
        rw [gPartialLeg_inv_val, graphFrame, fromBlocks_mul_fromRows]
        congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.diagonal_mul, hV01, hV02, hV03, hV12, hV13, hV23])
      simp only [spPullback, hinv, dfModifiedHeavenly, frameMinor, det_fin_four, rowIdx]
      simp; ring
    apply Matrix.det_eq_zero_of_row_eq_zero 0
    intro j
    change deriv1 (affineEval (spPullback (gPartialLeg ({1, 2, 3} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly))
      U (symBasis 0 j) = 0
    have hsym := symBasis_isSymm (K := K) 0 j
    have hp : ∀ t : K, affineEval (spPullback (gPartialLeg ({1, 2, 3} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly)
        (U + t • symBasis 0 j) = 0 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 := fun t ↦ by
      rw [affineEval, hf (U + t • symBasis 0 j) (hU.add (hsym.smul t))]
      fin_cases j <;> simp [symBasis, Matrix.single, h11, h12, h13, h22, h23, h33]
    exact deriv1_eq_of_poly4 hp
  · -- S = {1, 2}: rows 0 and 3 only have cols 1, 2 nonzero and their 2×2 minor is -(u23/2)*f0 = 0
    have hSeq : S = {1, 2} := by ext i; fin_cases i <;> simp [h0, h1, h2, h3]
    subst hSeq
    have h11 : U 1 1 = 0 := hU_S 1 (by decide) 1 (by decide)
    have h12 : U 1 2 = 0 := hU_S 1 (by decide) 2 (by decide)
    have h22 : U 2 2 = 0 := hU_S 2 (by decide) 2 (by decide)
    have hf : ∀ V : Mat4 K, V.IsSymm →
        spPullback (gPartialLeg ({1, 2} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly (graphFrame V) =
          V 0 1 * V 1 2 + V 0 1 * V 2 2 * V 3 3 - V 0 1 * V 2 3 ^ 2 - V 0 2 * V 1 1
          - V 0 2 * V 1 2 * V 3 3 + V 0 2 * V 1 3 * V 2 3 + V 0 3 * V 1 2 * V 2 3
          - V 0 3 * V 1 3 * V 2 2 := by
      intro V hV
      have hV01 : V 1 0 = V 0 1 := congrFun (congrFun hV 0) 1
      have hV02 : V 2 0 = V 0 2 := congrFun (congrFun hV 0) 2
      have hV03 : V 3 0 = V 0 3 := congrFun (congrFun hV 0) 3
      have hV12 : V 2 1 = V 1 2 := congrFun (congrFun hV 1) 2
      have hV13 : V 3 1 = V 1 3 := congrFun (congrFun hV 1) 3
      have hV23 : V 3 2 = V 2 3 := congrFun (congrFun hV 2) 3
      have hinv : (gPartialLeg ({1, 2} : Finset (Fin 4)))⁻¹.val * graphFrame V =
          Matrix.fromRows
            !![1, 0, 0, 0; -V 0 1, -V 1 1, -V 1 2, -V 1 3; -V 0 2, -V 1 2, -V 2 2, -V 2 3; 0, 0, 0, 1]
            !![V 0 0, V 0 1, V 0 2, V 0 3; 0, 1, 0, 0; 0, 0, 1, 0; V 0 3, V 1 3, V 2 3, V 3 3] := by
        rw [gPartialLeg_inv_val, graphFrame, fromBlocks_mul_fromRows]
        congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.diagonal_mul, hV01, hV02, hV03, hV12, hV13, hV23])
      simp only [spPullback, hinv, dfModifiedHeavenly, frameMinor, det_fin_four, rowIdx]
      simp; ring
    have hfU : -U 0 1 * U 2 3 ^ 2 + U 0 2 * U 1 3 * U 2 3 = 0 := by
      rw [hf U hU, h11, h12, h22] at hF0; linear_combination hF0
    have hGeq : symbolMat (affineEval (spPullback (gPartialLeg ({1, 2} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly)) U =
        !![0, -U 2 3 ^ 2 / 2, U 1 3 * U 2 3 / 2, 0;
           -U 2 3 ^ 2 / 2, -U 0 2, (U 0 1 - U 0 2 * U 3 3 + U 0 3 * U 2 3) / 2, U 0 2 * U 2 3 / 2;
           U 1 3 * U 2 3 / 2, (U 0 1 - U 0 2 * U 3 3 + U 0 3 * U 2 3) / 2, U 0 1 * U 3 3 - U 0 3 * U 1 3,
             -U 0 1 * U 2 3 + U 0 2 * U 1 3 / 2;
           0, U 0 2 * U 2 3 / 2, -U 0 1 * U 2 3 + U 0 2 * U 1 3 / 2, 0] := by
      apply symbolMat_eq_of_deriv1 (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      intro H hH
      have hh01 : H 1 0 = H 0 1 := congrFun (congrFun hH 0) 1
      have hh02 : H 2 0 = H 0 2 := congrFun (congrFun hH 0) 2
      have hh03 : H 3 0 = H 0 3 := congrFun (congrFun hH 0) 3
      have hh12 : H 2 1 = H 1 2 := congrFun (congrFun hH 1) 2
      have hh13 : H 3 1 = H 1 3 := congrFun (congrFun hH 1) 3
      have hh23 : H 3 2 = H 2 3 := congrFun (congrFun hH 2) 3
      have hp : ∀ t : K, affineEval (spPullback (gPartialLeg ({1, 2} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly) (U + t • H) =
          (-U 0 1 * U 2 3 ^ 2 + U 0 2 * U 1 3 * U 2 3)
          + (-U 2 3 ^ 2 * H 0 1 + U 1 3 * U 2 3 * H 0 2 - U 0 2 * H 1 1
            + (U 0 1 - U 0 2 * U 3 3 + U 0 3 * U 2 3) * H 1 2 + U 0 2 * U 2 3 * H 1 3
            + (U 0 1 * U 3 3 - U 0 3 * U 1 3) * H 2 2
            + (-2 * U 0 1 * U 2 3 + U 0 2 * U 1 3) * H 2 3) * t
          + (H 0 1 * H 1 2 + U 0 1 * H 2 2 * H 3 3 + H 0 1 * H 2 2 * U 3 3 - U 0 1 * H 2 3 ^ 2
            - 2 * H 0 1 * U 2 3 * H 2 3 - H 0 2 * H 1 1 - U 0 2 * H 1 2 * H 3 3 - H 0 2 * H 1 2 * U 3 3
            + U 0 2 * H 1 3 * H 2 3 + H 0 2 * U 1 3 * H 2 3 + H 0 2 * H 1 3 * U 2 3
            + U 0 3 * H 1 2 * H 2 3 + H 0 3 * H 1 2 * U 2 3 - U 0 3 * H 1 3 * H 2 2 - H 0 3 * U 1 3 * H 2 2) * t ^ 2
          + (H 0 1 * H 2 2 * H 3 3 - H 0 1 * H 2 3 ^ 2 - H 0 2 * H 1 2 * H 3 3 + H 0 2 * H 1 3 * H 2 3
            + H 0 3 * H 1 2 * H 2 3 - H 0 3 * H 1 3 * H 2 2) * t ^ 3
          + 0 * t ^ 4 := fun t ↦ by
        rw [affineEval, hf (U + t • H) (hU.add (hH.smul t))]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h11, h12, h22]; ring
      rw [deriv1_eq_of_poly4 hp]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
        hh01, hh02, hh03, hh12, hh13, hh23]; ring
    rw [hGeq, det_fin_four]; simp
    linear_combination (1 / 4 : K) * U 2 3 ^ 2 * (-U 0 1 * U 2 3 ^ 2 + U 0 2 * U 1 3 * U 2 3) * hfU
  · -- S = {1, 3}: row 2 of `G` is identically zero
    have hSeq : S = {1, 3} := by ext i; fin_cases i <;> simp [h0, h1, h2, h3]
    subst hSeq
    have h11 : U 1 1 = 0 := hU_S 1 (by decide) 1 (by decide)
    have h13 : U 1 3 = 0 := hU_S 1 (by decide) 3 (by decide)
    have h33 : U 3 3 = 0 := hU_S 3 (by decide) 3 (by decide)
    have hf : ∀ V : Mat4 K, V.IsSymm →
        spPullback (gPartialLeg ({1, 3} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly (graphFrame V) =
          -V 0 1 * V 1 2 * V 3 3 + V 0 1 * V 1 3 * V 2 3 - V 0 1
          + V 0 2 * V 1 1 * V 3 3 - V 0 2 * V 1 3 ^ 2
          - V 0 3 * V 1 1 * V 2 3 + V 0 3 * V 1 2 * V 1 3 := by
      intro V hV
      have hV01 : V 1 0 = V 0 1 := congrFun (congrFun hV 0) 1
      have hV02 : V 2 0 = V 0 2 := congrFun (congrFun hV 0) 2
      have hV03 : V 3 0 = V 0 3 := congrFun (congrFun hV 0) 3
      have hV12 : V 2 1 = V 1 2 := congrFun (congrFun hV 1) 2
      have hV13 : V 3 1 = V 1 3 := congrFun (congrFun hV 1) 3
      have hV23 : V 3 2 = V 2 3 := congrFun (congrFun hV 2) 3
      have hinv : (gPartialLeg ({1, 3} : Finset (Fin 4)))⁻¹.val * graphFrame V =
          Matrix.fromRows
            !![1, 0, 0, 0; -V 0 1, -V 1 1, -V 1 2, -V 1 3; 0, 0, 1, 0; -V 0 3, -V 1 3, -V 2 3, -V 3 3]
            !![V 0 0, V 0 1, V 0 2, V 0 3; 0, 1, 0, 0; V 0 2, V 1 2, V 2 2, V 2 3; 0, 0, 0, 1] := by
        rw [gPartialLeg_inv_val, graphFrame, fromBlocks_mul_fromRows]
        congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.diagonal_mul, hV01, hV02, hV03, hV12, hV13, hV23])
      simp only [spPullback, hinv, dfModifiedHeavenly, frameMinor, det_fin_four, rowIdx]
      simp; ring
    apply Matrix.det_eq_zero_of_row_eq_zero 2
    intro j
    change deriv1 (affineEval (spPullback (gPartialLeg ({1, 3} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly))
      U (symBasis 2 j) = 0
    have hsym := symBasis_isSymm (K := K) 2 j
    have hp : ∀ t : K, affineEval (spPullback (gPartialLeg ({1, 3} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly)
        (U + t • symBasis 2 j) = -U 0 1 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 := fun t ↦ by
      rw [affineEval, hf (U + t • symBasis 2 j) (hU.add (hsym.smul t))]
      fin_cases j <;> simp [symBasis, Matrix.single, h11, h13, h33]
    exact deriv1_eq_of_poly4 hp
  · exfalso; tauto
  · -- S = {2, 3}: rows 0 and 1 are proportional (`[0, 0, -u12/2, 0]` and `[0, 0, -u02/2, 0]`)
    have hSeq : S = {2, 3} := by ext i; fin_cases i <;> simp [h0, h1, h2, h3]
    subst hSeq
    have h22 : U 2 2 = 0 := hU_S 2 (by decide) 2 (by decide)
    have h23 : U 2 3 = 0 := hU_S 2 (by decide) 3 (by decide)
    have h33 : U 3 3 = 0 := hU_S 3 (by decide) 3 (by decide)
    have hf : ∀ V : Mat4 K, V.IsSymm →
        spPullback (gPartialLeg ({2, 3} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly (graphFrame V) =
          V 0 1 * V 2 2 - V 0 2 * V 1 2 - V 0 2 * V 3 3 + V 0 3 * V 2 3 := by
      intro V hV
      have hV01 : V 1 0 = V 0 1 := congrFun (congrFun hV 0) 1
      have hV02 : V 2 0 = V 0 2 := congrFun (congrFun hV 0) 2
      have hV03 : V 3 0 = V 0 3 := congrFun (congrFun hV 0) 3
      have hV12 : V 2 1 = V 1 2 := congrFun (congrFun hV 1) 2
      have hV13 : V 3 1 = V 1 3 := congrFun (congrFun hV 1) 3
      have hV23 : V 3 2 = V 2 3 := congrFun (congrFun hV 2) 3
      have hinv : (gPartialLeg ({2, 3} : Finset (Fin 4)))⁻¹.val * graphFrame V =
          Matrix.fromRows
            !![1, 0, 0, 0; 0, 1, 0, 0; -V 0 2, -V 1 2, -V 2 2, -V 2 3; -V 0 3, -V 1 3, -V 2 3, -V 3 3]
            !![V 0 0, V 0 1, V 0 2, V 0 3; V 0 1, V 1 1, V 1 2, V 1 3; 0, 0, 1, 0; 0, 0, 0, 1] := by
        rw [gPartialLeg_inv_val, graphFrame, fromBlocks_mul_fromRows]
        congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.diagonal_mul, hV01, hV02, hV03, hV12, hV13, hV23])
      simp only [spPullback, hinv, dfModifiedHeavenly, frameMinor, det_fin_four, rowIdx]
      simp; ring
    have hGeq : symbolMat (affineEval (spPullback (gPartialLeg ({2, 3} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly)) U =
        !![0, 0, -U 1 2 / 2, 0;
           0, 0, -U 0 2 / 2, 0;
           -U 1 2 / 2, -U 0 2 / 2, U 0 1, U 0 3 / 2;
           0, 0, U 0 3 / 2, -U 0 2] := by
      apply symbolMat_eq_of_deriv1 (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      intro H hH
      have hh02 : H 2 0 = H 0 2 := congrFun (congrFun hH 0) 2
      have hh12 : H 2 1 = H 1 2 := congrFun (congrFun hH 1) 2
      have hh23 : H 3 2 = H 2 3 := congrFun (congrFun hH 2) 3
      have hp : ∀ t : K, affineEval (spPullback (gPartialLeg ({2, 3} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly) (U + t • H) =
          (-U 0 2 * U 1 2)
          + (-U 1 2 * H 0 2 - U 0 2 * H 1 2 + U 0 1 * H 2 2 + U 0 3 * H 2 3 - U 0 2 * H 3 3) * t
          + (H 0 1 * H 2 2 - H 0 2 * H 1 2 - H 0 2 * H 3 3 + H 0 3 * H 2 3) * t ^ 2
          + 0 * t ^ 3 + 0 * t ^ 4 := fun t ↦ by
        rw [affineEval, hf (U + t • H) (hU.add (hH.smul t))]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h22, h23, h33]; ring
      rw [deriv1_eq_of_poly4 hp]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, hh02, hh12, hh23]; ring
    rw [hGeq, det_fin_four]; simp
  · exfalso; tauto
  · exfalso; tauto
  · exfalso; tauto

omit [CharZero K] in
/-- For a singleton chart `S = {k}` (`k ∈ {1, 2, 3}`) with `U k k = 0` and `U 0 k ≠ 0`,
`gShear (diag(1, 0, 0, 0))` moves `(gPartialLeg {k})⁻¹ * graphFrame U * A₀` into the affine chart. -/
private theorem dfMod_shear_singleton_det_ne_zero {k : Fin 4} (hk : k = 1 ∨ k = 2 ∨ k = 3)
    {L : Frame4 K} {U A : Mat4 K} (hU : U.IsSymm) (hA : IsUnit A.det)
    (hchart : (gPartialLeg ({k} : Finset (Fin 4))).val * L = graphFrame U * A)
    (hUkk : U k k = 0) (hU0k : U 0 k ≠ 0) :
    (Matrix.toRows₁ ((gShear (Matrix.diagonal ![(1 : K), 0, 0, 0]) (Matrix.isSymm_diagonal _)).val * L)).det ≠ 0 := by
  have hL : L = (gPartialLeg ({k} : Finset (Fin 4)))⁻¹.val * graphFrame U * A := by
    calc L = ((gPartialLeg ({k} : Finset (Fin 4)))⁻¹ * gPartialLeg ({k} : Finset (Fin 4))).val * L := by
          rw [inv_mul_cancel]; simp
      _ = (gPartialLeg ({k} : Finset (Fin 4)))⁻¹.val * ((gPartialLeg ({k} : Finset (Fin 4))).val * L) := by
          change ((gPartialLeg ({k} : Finset (Fin 4)))⁻¹.val * (gPartialLeg ({k} : Finset (Fin 4))).val) * L = _
          rw [Matrix.mul_assoc]
      _ = _ := by rw [hchart, Matrix.mul_assoc]
  have h01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
  have h02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
  have h03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
  have h12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
  have h13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
  have h23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
  have hmul : (gShear (Matrix.diagonal ![(1 : K), 0, 0, 0]) (Matrix.isSymm_diagonal _)).val * L =
      (((gShear (Matrix.diagonal ![(1 : K), 0, 0, 0]) (Matrix.isSymm_diagonal _)).val *
        ((gPartialLeg ({k} : Finset (Fin 4)))⁻¹.val * graphFrame U)) : Frame4 K) * A := by
    rw [hL, ← Matrix.mul_assoc]
  rw [hmul]
  rcases hk with rfl | rfl | rfl
  · have hinv : (gPartialLeg ({1} : Finset (Fin 4)))⁻¹.val * graphFrame U =
        Matrix.fromRows
          !![1, 0, 0, 0; -U 0 1, 0, -U 1 2, -U 1 3; 0, 0, 1, 0; 0, 0, 0, 1]
          !![U 0 0, U 0 1, U 0 2, U 0 3; 0, 1, 0, 0; U 0 2, U 1 2, U 2 2, U 2 3; U 0 3, U 1 3, U 2 3, U 3 3] := by
      rw [gPartialLeg_inv_val, graphFrame, fromBlocks_mul_fromRows]
      congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.diagonal_mul, h01, h02, h03, h12, h13, h23, hUkk])
    rw [hinv, gShear, fromBlocks_mul_fromRows, fromRows_mul, Matrix.toRows₁_fromRows, Matrix.det_mul]
    have hdet : ((1 : Mat4 K) * !![1, 0, 0, 0; -U 0 1, 0, -U 1 2, -U 1 3; 0, 0, 1, 0; 0, 0, 0, 1] +
        Matrix.diagonal ![1, 0, 0, 0] * !![U 0 0, U 0 1, U 0 2, U 0 3; 0, 1, 0, 0;
          U 0 2, U 1 2, U 2 2, U 2 3; U 0 3, U 1 3, U 2 3, U 3 3]).det = U 0 1 ^ 2 := by
      simp [Matrix.diagonal_mul, det_fin_four]; ring
    rw [hdet]; exact mul_ne_zero (pow_ne_zero 2 hU0k) hA.ne_zero
  · have hinv : (gPartialLeg ({2} : Finset (Fin 4)))⁻¹.val * graphFrame U =
        Matrix.fromRows
          !![1, 0, 0, 0; 0, 1, 0, 0; -U 0 2, -U 1 2, 0, -U 2 3; 0, 0, 0, 1]
          !![U 0 0, U 0 1, U 0 2, U 0 3; U 0 1, U 1 1, U 1 2, U 1 3; 0, 0, 1, 0; U 0 3, U 1 3, U 2 3, U 3 3] := by
      rw [gPartialLeg_inv_val, graphFrame, fromBlocks_mul_fromRows]
      congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.diagonal_mul, h01, h02, h03, h12, h13, h23, hUkk])
    rw [hinv, gShear, fromBlocks_mul_fromRows, fromRows_mul, Matrix.toRows₁_fromRows, Matrix.det_mul]
    have hdet : ((1 : Mat4 K) * !![1, 0, 0, 0; 0, 1, 0, 0; -U 0 2, -U 1 2, 0, -U 2 3; 0, 0, 0, 1] +
        Matrix.diagonal ![1, 0, 0, 0] * !![U 0 0, U 0 1, U 0 2, U 0 3; U 0 1, U 1 1, U 1 2, U 1 3;
          0, 0, 1, 0; U 0 3, U 1 3, U 2 3, U 3 3]).det = U 0 2 ^ 2 := by
      simp [Matrix.diagonal_mul, det_fin_four]; ring
    rw [hdet]; exact mul_ne_zero (pow_ne_zero 2 hU0k) hA.ne_zero
  · have hinv : (gPartialLeg ({3} : Finset (Fin 4)))⁻¹.val * graphFrame U =
        Matrix.fromRows
          !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; -U 0 3, -U 1 3, -U 2 3, 0]
          !![U 0 0, U 0 1, U 0 2, U 0 3; U 0 1, U 1 1, U 1 2, U 1 3; U 0 2, U 1 2, U 2 2, U 2 3; 0, 0, 0, 1] := by
      rw [gPartialLeg_inv_val, graphFrame, fromBlocks_mul_fromRows]
      congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.diagonal_mul, h01, h02, h03, h12, h13, h23, hUkk])
    rw [hinv, gShear, fromBlocks_mul_fromRows, fromRows_mul, Matrix.toRows₁_fromRows, Matrix.det_mul]
    have hdet : ((1 : Mat4 K) * !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; -U 0 3, -U 1 3, -U 2 3, 0] +
        Matrix.diagonal ![1, 0, 0, 0] * !![U 0 0, U 0 1, U 0 2, U 0 3; U 0 1, U 1 1, U 1 2, U 1 3;
          U 0 2, U 1 2, U 2 2, U 2 3; 0, 0, 0, 1]).det = U 0 3 ^ 2 := by
      simp [Matrix.diagonal_mul, det_fin_four]; ring
    rw [hdet]; exact mul_ne_zero (pow_ne_zero 2 hU0k) hA.ne_zero

/-- Reference symmetric matrix `P₃ = E₀₃ + E₃₀` for the modified heavenly equation. -/
def dfModRefMat : Mat4 K := !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]

/-- Every nondegenerate point of `dfModifiedHeavenly` can be moved by `Stab(dfModifiedHeavenly)`
into the affine chart `det(toRows₁ L) ≠ 0`. -/
private theorem dfMod_exists_stab_to_affine {L : Frame4 K}
    (hnd : IsNondegenPoint dfModifiedHeavenly L) :
    ∃ g : Matrix.symplecticGroup (Fin 4) K, InSpStab dfModifiedHeavenly g ∧
      (Matrix.toRows₁ (g.val * L)).det ≠ 0 := by
  obtain ⟨S, U₀, A₀, hU₀, hA₀, hchart₀, hU₀_S⟩ := exists_partialLeg_graphFrame hnd.1
  let S₁ : Finset (Fin 4) := S.filter (fun i ↦ i = 0)
  let S₂ : Finset (Fin 4) := S.filter (fun i ↦ i ≠ 0)
  have hg₁_stab : InSpStab (dfModifiedHeavenly (K := K)) (gPartialLeg S₁) := by
    by_cases h0 : (0 : Fin 4) ∈ S
    · have : S₁ = {0} := by ext i; fin_cases i <;> simp [S₁, h0]
      rw [this]; exact gPartialLeg0_mem_stab_dfMod
    · have hS₁ : S₁ = ∅ := by ext i; fin_cases i <;> simp [S₁, h0]
      have hleg_one : gPartialLeg (K := K) S₁ = 1 := by
        rw [hS₁]; apply Subtype.ext; change Matrix.fromBlocks _ _ _ _ = 1
        have hD : (Matrix.diagonal fun i : Fin 4 ↦ if i ∈ (∅ : Finset (Fin 4)) then (0 : K) else 1) = 1 := by
          ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
        have hE : (Matrix.diagonal fun i : Fin 4 ↦ if i ∈ (∅ : Finset (Fin 4)) then (1 : K) else 0) = 0 := by
          ext i j; simp
        rw [hD, hE, neg_zero]; exact Matrix.fromBlocks_one
      rw [hleg_one]; exact InSpStab.one _
  have hleg_fac : gPartialLeg (K := K) S = gPartialLeg S₂ * gPartialLeg S₁ := by
    apply Subtype.ext
    change Matrix.fromBlocks _ _ _ _ = Matrix.fromBlocks _ _ _ _ * Matrix.fromBlocks _ _ _ _
    rw [Matrix.fromBlocks_multiply]
    have hdisj : ∀ i : Fin 4, ¬(i ∈ S₂ ∧ i ∈ S₁) := fun i ⟨h2, h1⟩ ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : ∀ i : Fin 4, i ∈ S ↔ i ∈ S₁ ∨ i ∈ S₂ := fun i ↦ by
      simp only [S₁, S₂, Finset.mem_filter]; by_cases h : i = 0 <;> tauto
    have hblk : ∀ (a b c d : Fin 4 → K),
        (∀ i : Fin 4, a i = b i * c i + d i) →
        Matrix.diagonal a = Matrix.diagonal b * Matrix.diagonal c + Matrix.diagonal d := by
      intro a b c d h; ext i j; by_cases hij : i = j
      · subst hij; simp [h i]
      · simp [hij]
    congr 1
    · ext i j; by_cases hij : i = j
      · subst hij; by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂
        · exact absurd ⟨h2, h1⟩ (hdisj i)
        · simp [hunion i, h1, h2]
        · simp [hunion i, h1, h2]
        · simp [hunion i, h1, h2]
      · simp [hij]
    · ext i j; by_cases hij : i = j
      · subst hij; by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂
        · exact absurd ⟨h2, h1⟩ (hdisj i)
        · simp [hunion i, h1, h2]
        · simp [hunion i, h1, h2]
        · simp [hunion i, h1, h2]
      · simp [hij]
    · ext i j; by_cases hij : i = j
      · subst hij; by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂
        · exact absurd ⟨h2, h1⟩ (hdisj i)
        · simp [hunion i, h1, h2]
        · simp [hunion i, h1, h2]
        · simp [hunion i, h1, h2]
      · simp [hij]
    · ext i j; by_cases hij : i = j
      · subst hij; by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂
        · exact absurd ⟨h2, h1⟩ (hdisj i)
        · simp [hunion i, h1, h2]
        · simp [hunion i, h1, h2]
        · simp [hunion i, h1, h2]
      · simp [hij]
  set L₁ := (gPartialLeg S₁).val * L
  have hnd₁ : IsNondegenPoint dfModifiedHeavenly L₁ :=
    isNondegenPoint_of_stab isPluckerForm_dfModifiedHeavenly hg₁_stab hnd
  have hchart₁ : (gPartialLeg S₂).val * L₁ = graphFrame U₀ * A₀ := by
    rw [← Matrix.mul_assoc]; change (gPartialLeg S₂ * gPartialLeg S₁).val * L = _
    rw [← hleg_fac]; exact hchart₀
  have hnot0 : (0 : Fin 4) ∉ S₂ := fun h ↦ (Finset.mem_filter.mp h).2 rfl
  have ⟨hF0, hdetG⟩ := symbolMat_det_ne_zero_in_chart isPluckerForm_dfModifiedHeavenly hnd₁ hU₀ hA₀ hchart₁
  have hU₀_S₂ : ∀ i ∈ S₂, ∀ j ∈ S₂, U₀ i j = 0 := fun i hi j hj ↦
    hU₀_S i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
  by_cases hge2 : (1 : Fin 4) ∈ S₂ ∧ (2 : Fin 4) ∈ S₂ ∨
      (1 : Fin 4) ∈ S₂ ∧ (3 : Fin 4) ∈ S₂ ∨ (2 : Fin 4) ∈ S₂ ∧ (3 : Fin 4) ∈ S₂
  · exact absurd (dfMod_det_symbol_zero_of_ge2 hnot0 hge2 hU₀ hU₀_S₂ hF0) hdetG
  · by_cases h1 : (1 : Fin 4) ∈ S₂
    · have hS₂_eq : S₂ = {1} := by ext i; fin_cases i <;> simp [hnot0, h1] <;> tauto
      rw [hS₂_eq] at hchart₁ hF0 hdetG
      have hU11 : U₀ 1 1 = 0 := hU₀_S₂ 1 h1 1 h1
      have hU01_ne : U₀ 0 1 ≠ 0 := by
        intro h01
        have hf1 : ∀ V : Mat4 K, V.IsSymm →
            spPullback (gPartialLeg ({1} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly (graphFrame V) =
              V 0 1 * V 1 2 - V 0 1 * V 3 3 - V 0 2 * V 1 1 + V 0 3 * V 1 3 := by
          intro V hV
          have hV01 : V 1 0 = V 0 1 := congrFun (congrFun hV 0) 1
          have hV02 : V 2 0 = V 0 2 := congrFun (congrFun hV 0) 2
          have hV03 : V 3 0 = V 0 3 := congrFun (congrFun hV 0) 3
          have hV12 : V 2 1 = V 1 2 := congrFun (congrFun hV 1) 2
          have hV13 : V 3 1 = V 1 3 := congrFun (congrFun hV 1) 3
          have hV23 : V 3 2 = V 2 3 := congrFun (congrFun hV 2) 3
          have hinv : (gPartialLeg ({1} : Finset (Fin 4)))⁻¹.val * graphFrame V =
              Matrix.fromRows
                !![1, 0, 0, 0; -V 0 1, -V 1 1, -V 1 2, -V 1 3; 0, 0, 1, 0; 0, 0, 0, 1]
                !![V 0 0, V 0 1, V 0 2, V 0 3; 0, 1, 0, 0; V 0 2, V 1 2, V 2 2, V 2 3; V 0 3, V 1 3, V 2 3, V 3 3] := by
            rw [gPartialLeg_inv_val, graphFrame, fromBlocks_mul_fromRows]
            congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.diagonal_mul, hV01, hV02, hV03, hV12, hV13, hV23])
          simp only [spPullback, hinv, dfModifiedHeavenly, frameMinor, det_fin_four, rowIdx]
          simp; ring
        have hrow2 : ∀ j : Fin 4,
            symbolMat (affineEval (spPullback (gPartialLeg ({1} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly)) U₀ 2 j = 0 := by
          intro j
          change deriv1 (affineEval (spPullback (gPartialLeg ({1} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly))
            U₀ (symBasis 2 j) = 0
          have hsym := symBasis_isSymm (K := K) 2 j
          have hp : ∀ t : K, affineEval (spPullback (gPartialLeg ({1} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly)
              (U₀ + t • symBasis 2 j) = U₀ 0 3 * U₀ 1 3 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 := fun t ↦ by
            rw [affineEval, hf1 (U₀ + t • symBasis 2 j) (hU₀.add (hsym.smul t))]
            fin_cases j <;> simp [symBasis, Matrix.single, hU11, h01]
          exact deriv1_eq_of_poly4 hp
        exact hdetG (Matrix.det_eq_zero_of_row_eq_zero 2 hrow2)
      refine ⟨gShear (Matrix.diagonal ![1, 0, 0, 0]) (Matrix.isSymm_diagonal _) * gPartialLeg S₁,
        (gShear0_mem_stab_dfMod 1).mul hg₁_stab, ?_⟩
      simpa [L₁, Matrix.mul_assoc] using
        dfMod_shear_singleton_det_ne_zero (Or.inl rfl) hU₀ hA₀ hchart₁ hU11 hU01_ne
    · by_cases h2 : (2 : Fin 4) ∈ S₂
      · have h3 : (3 : Fin 4) ∉ S₂ := fun h ↦ hge2 (Or.inr (Or.inr ⟨h2, h⟩))
        have hS₂_eq : S₂ = {2} := by ext i; fin_cases i <;> simp [hnot0, h1, h2, h3]
        rw [hS₂_eq] at hchart₁ hF0 hdetG
        have hU22 : U₀ 2 2 = 0 := hU₀_S₂ 2 h2 2 h2
        have hU02_ne : U₀ 0 2 ≠ 0 := by
          intro h02
          have hf2 : ∀ V : Mat4 K, V.IsSymm →
              spPullback (gPartialLeg ({2} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly (graphFrame V) =
                V 0 1 * V 2 2 * V 3 3 - V 0 1 * V 2 3 ^ 2 - V 0 2 * V 1 2 * V 3 3
                + V 0 2 * V 1 3 * V 2 3 + V 0 2 + V 0 3 * V 1 2 * V 2 3 - V 0 3 * V 1 3 * V 2 2 := by
            intro V hV
            have hV01 : V 1 0 = V 0 1 := congrFun (congrFun hV 0) 1
            have hV02 : V 2 0 = V 0 2 := congrFun (congrFun hV 0) 2
            have hV03 : V 3 0 = V 0 3 := congrFun (congrFun hV 0) 3
            have hV12 : V 2 1 = V 1 2 := congrFun (congrFun hV 1) 2
            have hV13 : V 3 1 = V 1 3 := congrFun (congrFun hV 1) 3
            have hV23 : V 3 2 = V 2 3 := congrFun (congrFun hV 2) 3
            have hinv : (gPartialLeg ({2} : Finset (Fin 4)))⁻¹.val * graphFrame V =
                Matrix.fromRows
                  !![1, 0, 0, 0; 0, 1, 0, 0; -V 0 2, -V 1 2, -V 2 2, -V 2 3; 0, 0, 0, 1]
                  !![V 0 0, V 0 1, V 0 2, V 0 3; V 0 1, V 1 1, V 1 2, V 1 3; 0, 0, 1, 0; V 0 3, V 1 3, V 2 3, V 3 3] := by
              rw [gPartialLeg_inv_val, graphFrame, fromBlocks_mul_fromRows]
              congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;>
                simp [Matrix.diagonal_mul, hV01, hV02, hV03, hV12, hV13, hV23])
            simp only [spPullback, hinv, dfModifiedHeavenly, frameMinor, det_fin_four, rowIdx]
            simp; ring
          have hfU : -U₀ 0 1 * U₀ 2 3 ^ 2 + U₀ 0 3 * U₀ 1 2 * U₀ 2 3 = 0 := by
            rw [hf2 U₀ hU₀, hU22, h02] at hF0; linear_combination hF0
          have hGeq : symbolMat (affineEval (spPullback (gPartialLeg ({2} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly)) U₀ =
              !![0, -U₀ 2 3 ^ 2 / 2, (-U₀ 1 2 * U₀ 3 3 + U₀ 1 3 * U₀ 2 3 + 1) / 2, U₀ 1 2 * U₀ 2 3 / 2;
                 -U₀ 2 3 ^ 2 / 2, 0, U₀ 0 3 * U₀ 2 3 / 2, 0;
                 (-U₀ 1 2 * U₀ 3 3 + U₀ 1 3 * U₀ 2 3 + 1) / 2, U₀ 0 3 * U₀ 2 3 / 2,
                   U₀ 0 1 * U₀ 3 3 - U₀ 0 3 * U₀ 1 3, -U₀ 0 1 * U₀ 2 3 + U₀ 0 3 * U₀ 1 2 / 2;
                 U₀ 1 2 * U₀ 2 3 / 2, 0, -U₀ 0 1 * U₀ 2 3 + U₀ 0 3 * U₀ 1 2 / 2, 0] := by
            apply symbolMat_eq_of_deriv1 (by ext i j; fin_cases i <;> fin_cases j <;> simp)
            intro H hH
            have hh01 : H 1 0 = H 0 1 := congrFun (congrFun hH 0) 1
            have hh02 : H 2 0 = H 0 2 := congrFun (congrFun hH 0) 2
            have hh03 : H 3 0 = H 0 3 := congrFun (congrFun hH 0) 3
            have hh12 : H 2 1 = H 1 2 := congrFun (congrFun hH 1) 2
            have hh13 : H 3 1 = H 1 3 := congrFun (congrFun hH 1) 3
            have hh23 : H 3 2 = H 2 3 := congrFun (congrFun hH 2) 3
            have hp : ∀ t : K, affineEval (spPullback (gPartialLeg ({2} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly) (U₀ + t • H) =
                (-U₀ 0 1 * U₀ 2 3 ^ 2 + U₀ 0 3 * U₀ 1 2 * U₀ 2 3)
                + (-U₀ 2 3 ^ 2 * H 0 1 + (-U₀ 1 2 * U₀ 3 3 + U₀ 1 3 * U₀ 2 3 + 1) * H 0 2
                  + U₀ 1 2 * U₀ 2 3 * H 0 3 + U₀ 0 3 * U₀ 2 3 * H 1 2
                  + (U₀ 0 1 * U₀ 3 3 - U₀ 0 3 * U₀ 1 3) * H 2 2
                  + (-2 * U₀ 0 1 * U₀ 2 3 + U₀ 0 3 * U₀ 1 2) * H 2 3) * t
                + (U₀ 0 1 * H 2 2 * H 3 3 + H 0 1 * H 2 2 * U₀ 3 3 - U₀ 0 1 * H 2 3 ^ 2
                  - 2 * H 0 1 * U₀ 2 3 * H 2 3 - H 0 2 * U₀ 1 2 * H 3 3 - H 0 2 * H 1 2 * U₀ 3 3
                  + H 0 2 * U₀ 1 3 * H 2 3 + H 0 2 * H 1 3 * U₀ 2 3
                  + U₀ 0 3 * H 1 2 * H 2 3 + H 0 3 * U₀ 1 2 * H 2 3 + H 0 3 * H 1 2 * U₀ 2 3
                  - U₀ 0 3 * H 1 3 * H 2 2 - H 0 3 * U₀ 1 3 * H 2 2) * t ^ 2
                + (H 0 1 * H 2 2 * H 3 3 - H 0 1 * H 2 3 ^ 2 - H 0 2 * H 1 2 * H 3 3
                  + H 0 2 * H 1 3 * H 2 3 + H 0 3 * H 1 2 * H 2 3 - H 0 3 * H 1 3 * H 2 2) * t ^ 3
                + 0 * t ^ 4 := fun t ↦ by
              rw [affineEval, hf2 (U₀ + t • H) (hU₀.add (hH.smul t))]
              simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hU22, h02]; ring
            rw [deriv1_eq_of_poly4 hp]
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
              hh01, hh02, hh03, hh12, hh13, hh23]; ring
          rw [hGeq, det_fin_four] at hdetG
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hdetG
          exact hdetG (by linear_combination (1 / 4 : K) * U₀ 2 3 ^ 2 *
            (-U₀ 0 1 * U₀ 2 3 ^ 2 + U₀ 0 3 * U₀ 1 2 * U₀ 2 3) * hfU)
        refine ⟨gShear (Matrix.diagonal ![1, 0, 0, 0]) (Matrix.isSymm_diagonal _) * gPartialLeg S₁,
          (gShear0_mem_stab_dfMod 1).mul hg₁_stab, ?_⟩
        simpa [L₁, Matrix.mul_assoc] using
          dfMod_shear_singleton_det_ne_zero (Or.inr (Or.inl rfl)) hU₀ hA₀ hchart₁ hU22 hU02_ne
      · by_cases h3 : (3 : Fin 4) ∈ S₂
        · have hS₂_eq : S₂ = {3} := by ext i; fin_cases i <;> simp [hnot0, h1, h2, h3]
          rw [hS₂_eq] at hchart₁ hF0 hdetG
          have hU33 : U₀ 3 3 = 0 := hU₀_S₂ 3 h3 3 h3
          have hU03_ne : U₀ 0 3 ≠ 0 := by
            intro h03
            have hf3 : ∀ V : Mat4 K, V.IsSymm →
                spPullback (gPartialLeg ({3} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly (graphFrame V) =
                  -V 0 1 - V 0 2 * V 3 3 + V 0 3 * V 2 3 := by
              intro V hV
              have hV01 : V 1 0 = V 0 1 := congrFun (congrFun hV 0) 1
              have hV02 : V 2 0 = V 0 2 := congrFun (congrFun hV 0) 2
              have hV03 : V 3 0 = V 0 3 := congrFun (congrFun hV 0) 3
              have hV12 : V 2 1 = V 1 2 := congrFun (congrFun hV 1) 2
              have hV13 : V 3 1 = V 1 3 := congrFun (congrFun hV 1) 3
              have hV23 : V 3 2 = V 2 3 := congrFun (congrFun hV 2) 3
              have hinv : (gPartialLeg ({3} : Finset (Fin 4)))⁻¹.val * graphFrame V =
                  Matrix.fromRows
                    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; -V 0 3, -V 1 3, -V 2 3, -V 3 3]
                    !![V 0 0, V 0 1, V 0 2, V 0 3; V 0 1, V 1 1, V 1 2, V 1 3;
                       V 0 2, V 1 2, V 2 2, V 2 3; 0, 0, 0, 1] := by
                rw [gPartialLeg_inv_val, graphFrame, fromBlocks_mul_fromRows]
                congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;>
                  simp [Matrix.diagonal_mul, hV01, hV02, hV03, hV12, hV13, hV23])
              simp only [spPullback, hinv, dfModifiedHeavenly, frameMinor, det_fin_four, rowIdx]
              simp; ring
            have hrow2 : ∀ j : Fin 4,
                symbolMat (affineEval (spPullback (gPartialLeg ({3} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly)) U₀ 2 j = 0 := by
              intro j
              change deriv1 (affineEval (spPullback (gPartialLeg ({3} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly))
                U₀ (symBasis 2 j) = 0
              have hsym := symBasis_isSymm (K := K) 2 j
              have hp : ∀ t : K, affineEval (spPullback (gPartialLeg ({3} : Finset (Fin 4)))⁻¹ dfModifiedHeavenly)
                  (U₀ + t • symBasis 2 j) = -U₀ 0 1 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 := fun t ↦ by
                rw [affineEval, hf3 (U₀ + t • symBasis 2 j) (hU₀.add (hsym.smul t))]
                fin_cases j <;> simp [symBasis, Matrix.single, hU33, h03]
              exact deriv1_eq_of_poly4 hp
            exact hdetG (Matrix.det_eq_zero_of_row_eq_zero 2 hrow2)
          refine ⟨gShear (Matrix.diagonal ![1, 0, 0, 0]) (Matrix.isSymm_diagonal _) * gPartialLeg S₁,
            (gShear0_mem_stab_dfMod 1).mul hg₁_stab, ?_⟩
          simpa [L₁, Matrix.mul_assoc] using
            dfMod_shear_singleton_det_ne_zero (Or.inr (Or.inr rfl)) hU₀ hA₀ hchart₁ hU33 hU03_ne
        · -- S₂ = ∅: `L₁` is already in the affine chart!
          have hS₂_eq : S₂ = ∅ := by ext i; fin_cases i <;> simp [hnot0, h1, h2, h3]
          have hleg_one : gPartialLeg (K := K) ∅ = 1 := by
            apply Subtype.ext; change Matrix.fromBlocks _ _ _ _ = 1
            have hD : (Matrix.diagonal fun i : Fin 4 ↦ if i ∈ (∅ : Finset (Fin 4)) then (0 : K) else 1) = 1 := by
              ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
            have hE : (Matrix.diagonal fun i : Fin 4 ↦ if i ∈ (∅ : Finset (Fin 4)) then (1 : K) else 0) = 0 := by
              ext i j; simp
            rw [hD, hE, neg_zero]; exact Matrix.fromBlocks_one
          rw [hS₂_eq, hleg_one] at hchart₁
          simp only [OneMemClass.coe_one, Matrix.one_mul] at hchart₁
          refine ⟨gPartialLeg S₁, hg₁_stab, ?_⟩
          show (Matrix.toRows₁ L₁).det ≠ 0
          rw [hchart₁, graphFrame, fromRows_mul, Matrix.toRows₁_fromRows, Matrix.one_mul]
          exact hA₀.ne_zero

/-- **Transitivity for Modified Heavenly (3):** `Stab_{Sp(8, K)}(dfModifiedHeavenly)` acts
transitively on `X^{nd}`. -/
theorem dfModifiedHeavenly_transitive : IsSpTransitive (dfModifiedHeavenly (K := K)) := by
  apply isSpTransitive_of_basepoint (graphFrame dfModRefMat)
  intro L hnd
  obtain ⟨g₀, hg₀_stab, hdetX⟩ := dfMod_exists_stab_to_affine hnd
  set L₁ := g₀.val * L
  have hnd₁ : IsNondegenPoint dfModifiedHeavenly L₁ :=
    isNondegenPoint_of_stab isPluckerForm_dfModifiedHeavenly hg₀_stab hnd
  have hXu : IsUnit (Matrix.toRows₁ L₁).det := isUnit_iff_ne_zero.mpr hdetX
  obtain ⟨hU, hL₁⟩ := lagrangian_eq_graphFrame_mul hnd₁.1 hXu
  set U := Matrix.toRows₂ L₁ * (Matrix.toRows₁ L₁)⁻¹
  have ⟨hF_U, hdetG_U⟩ := symbolMat_det_ne_zero_in_chart isPluckerForm_dfModifiedHeavenly hnd₁ hU hXu
    (show (1 : Matrix.symplecticGroup (Fin 4) K).val * L₁ = graphFrame U * Matrix.toRows₁ L₁ by
      rw [OneMemClass.coe_one, Matrix.one_mul]; exact hL₁)
  simp only [inv_one, spPullback_one] at hF_U hdetG_U
  rw [dfModifiedHeavenly_graphFrame hU] at hF_U
  -- Show `U 0 3 ≠ 0` from `det(symbolMat dfModifiedHeavenly U) ≠ 0`
  have hU03_ne : U 0 3 ≠ 0 := by
    intro h03
    have hGeq : symbolMat (affineEval dfModifiedHeavenly) U =
        !![0, -U 3 3 / 2, 1 / 2, U 1 3 / 2;
           -U 3 3 / 2, 0, 0, 0;
           1 / 2, 0, 0, 0;
           U 1 3 / 2, 0, 0, -U 0 1] := by
      apply symbolMat_eq_of_deriv1 (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      intro H hH
      have hh01 : H 1 0 = H 0 1 := congrFun (congrFun hH 0) 1
      have hh02 : H 2 0 = H 0 2 := congrFun (congrFun hH 0) 2
      have hh03 : H 3 0 = H 0 3 := congrFun (congrFun hH 0) 3
      have hp : ∀ t : K, affineEval dfModifiedHeavenly (U + t • H) =
          (U 0 2 - U 0 1 * U 3 3)
          + (-U 3 3 * H 0 1 + H 0 2 + U 1 3 * H 0 3 - U 0 1 * H 3 3) * t
          + (-H 0 1 * H 3 3 + H 0 3 * H 1 3) * t ^ 2
          + 0 * t ^ 3 + 0 * t ^ 4 := fun t ↦ by
        rw [affineEval, dfModifiedHeavenly_graphFrame (hU.add (hH.smul t))]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h03]; ring
      rw [deriv1_eq_of_poly4 hp]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, hh01, hh02, hh03]; ring
    rw [hGeq, det_fin_four] at hdetG_U
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hdetG_U
    exact hdetG_U (by ring)
  -- Step 1: `g₁ = gCongr A₁ ∈ Stab` kills `U 0 1` and sets `U 0 3 = 1`
  set A₁ : Mat4 K := !![U 0 3, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, U 0 1 / U 0 3, 0, 1]
  have hA₁_det : A₁.det = U 0 3 := by simp [A₁, det_fin_four]
  have hA₁_u : IsUnit A₁.det := isUnit_iff_ne_zero.mpr (by rw [hA₁_det]; exact hU03_ne)
  have hA₁_inv : A₁⁻¹ = !![(U 0 3)⁻¹, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, -(U 0 1 / U 0 3), 0, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A₁, Matrix.mul_apply, Fin.sum_univ_four, mul_inv_cancel₀ hU03_ne]
  have hg₁_stab : InSpStab dfModifiedHeavenly (gCongr A₁ hA₁_u) := by
    refine ⟨1, one_ne_zero, fun L' hL' ↦ ?_⟩
    rw [one_mul]
    have hpl : IsPluckerForm (spPullback (gCongr A₁ hA₁_u) dfModifiedHeavenly) :=
      isPluckerForm_dfModifiedHeavenly.pullback _
    refine (IsPluckerForm.eq_on_lagrangian_of_eq_on_symm hpl isPluckerForm_dfModifiedHeavenly
      fun V hV ↦ ?_) L' hL'
    rw [spPullback_gCongr_graphFrame isPluckerForm_dfModifiedHeavenly A₁ hA₁_u V, hA₁_det]
    have hVs : (A₁⁻¹.transpose * V * A₁⁻¹).IsSymm := by
      show (A₁⁻¹.transpose * V * A₁⁻¹).transpose = _
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hV.eq, Matrix.mul_assoc]
    rw [dfModifiedHeavenly_graphFrame hVs, dfModifiedHeavenly_graphFrame hV, hA₁_inv]
    have hV01 : V 1 0 = V 0 1 := congrFun (congrFun hV 0) 1
    have hV02 : V 2 0 = V 0 2 := congrFun (congrFun hV 0) 2
    have hV03 : V 3 0 = V 0 3 := congrFun (congrFun hV 0) 3
    have hV13 : V 3 1 = V 1 3 := congrFun (congrFun hV 1) 3
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      hV01, hV02, hV03, hV13]
    field_simp [hU03_ne]; ring
  set U₁ := A₁⁻¹.transpose * U * A₁⁻¹
  have hU₁ : U₁.IsSymm := by
    show (A₁⁻¹.transpose * U * A₁⁻¹).transpose = A₁⁻¹.transpose * U * A₁⁻¹
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hU.eq, Matrix.mul_assoc]
  -- Step 2: `g₂ = gCongr A₂ * gTranslate T₂ ∈ Stab` moves `U₁` to `dfModRefMat`
  set T₂ : Mat4 K :=
    !![-U₁ 0 0, 0, 0, 0;
       0, -U₁ 1 1, -U₁ 1 2, -U₁ 1 3;
       0, -U₁ 1 2, -U₁ 2 2, -U₁ 2 3;
       0, -U₁ 1 3, -U₁ 2 3, -U₁ 3 3]
  have hT₂ : T₂.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [T₂]
  set A₂ : Mat4 K := !![1, 0, 0, 0; 0, 1, U₁ 3 3, 0; 0, 0, 1, 0; 0, 0, -U₁ 1 3, 1]
  have hA₂_det : A₂.det = 1 := by simp [A₂, det_fin_four]
  have hA₂_u : IsUnit A₂.det := isUnit_iff_ne_zero.mpr (by rw [hA₂_det]; exact one_ne_zero)
  have hA₂_inv : A₂⁻¹ = !![1, 0, 0, 0; 0, 1, -U₁ 3 3, 0; 0, 0, 1, 0; 0, 0, U₁ 1 3, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, Matrix.mul_apply, Fin.sum_univ_four]
  let g₂ := gCongr A₂ hA₂_u * gTranslate T₂ hT₂
  have hg₂_stab : InSpStab dfModifiedHeavenly g₂ := by
    refine ⟨1, one_ne_zero, fun L' hL' ↦ ?_⟩
    rw [one_mul]
    have hpl : IsPluckerForm (spPullback g₂ dfModifiedHeavenly) :=
      isPluckerForm_dfModifiedHeavenly.pullback _
    refine (IsPluckerForm.eq_on_lagrangian_of_eq_on_symm hpl isPluckerForm_dfModifiedHeavenly
      fun V hV ↦ ?_) L' hL'
    have hmul : g₂.val * graphFrame V = graphFrame (A₂⁻¹.transpose * (V + T₂) * A₂⁻¹) * A₂ := by
      change (gCongr A₂ hA₂_u).val * (gTranslate T₂ hT₂).val * graphFrame V = _
      rw [Matrix.mul_assoc, gTranslate_mul_graphFrame, gCongr_mul_graphFrame]
    have hWs : (A₂⁻¹.transpose * (V + T₂) * A₂⁻¹).IsSymm := by
      show (A₂⁻¹.transpose * (V + T₂) * A₂⁻¹).transpose = _
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, (hV.add hT₂).eq, Matrix.mul_assoc]
    rw [spPullback, hmul, isPluckerForm_dfModifiedHeavenly.mul_right, hA₂_det, one_mul,
      dfModifiedHeavenly_graphFrame hWs, dfModifiedHeavenly_graphFrame hV, hA₂_inv]
    have hV01 : V 1 0 = V 0 1 := congrFun (congrFun hV 0) 1
    have hV02 : V 2 0 = V 0 2 := congrFun (congrFun hV 0) 2
    have hV03 : V 3 0 = V 0 3 := congrFun (congrFun hV 0) 3
    have hV13 : V 3 1 = V 1 3 := congrFun (congrFun hV 1) 3
    simp only [T₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      hV01, hV02, hV03, hV13]
    ring
  have hU₁_01 : U₁ 0 1 = 0 := by
    have h01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
    have h03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
    simp only [U₁, hA₁_inv, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      h01, h03]
    field_simp [hU03_ne]; ring
  have hU₁_03 : U₁ 0 3 = 1 := by
    have h03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
    simp only [U₁, hA₁_inv, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, h03]
    field_simp [hU03_ne]; ring
  have hU₁_02 : U₁ 0 2 = -U₁ 1 3 := by
    have h01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
    have h02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
    have h03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
    have h13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
    simp only [U₁, hA₁_inv, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      h01, h02, h03, h13]
    field_simp [hU03_ne]; linear_combination hF_U
  have hU₂_eq : A₂⁻¹.transpose * (U₁ + T₂) * A₂⁻¹ = dfModRefMat := by
    have h10 : U₁ 1 0 = U₁ 0 1 := congrFun (congrFun hU₁ 0) 1
    have h20 : U₁ 2 0 = U₁ 0 2 := congrFun (congrFun hU₁ 0) 2
    have h30 : U₁ 3 0 = U₁ 0 3 := congrFun (congrFun hU₁ 0) 3
    have h21 : U₁ 2 1 = U₁ 1 2 := congrFun (congrFun hU₁ 1) 2
    have h31 : U₁ 3 1 = U₁ 1 3 := congrFun (congrFun hU₁ 1) 3
    have h32 : U₁ 3 2 = U₁ 2 3 := congrFun (congrFun hU₁ 2) 3
    rw [hA₂_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [T₂, dfModRefMat, Matrix.mul_apply, Fin.sum_univ_four,
        h10, h20, h30, hU₁_01, hU₁_02, hU₁_03, h21, h31, h32]
  refine ⟨g₂ * gCongr A₁ hA₁_u * g₀, (hg₂_stab.mul hg₁_stab).mul hg₀_stab,
    A₂ * (A₁ * Matrix.toRows₁ L₁), by rw [Matrix.det_mul, Matrix.det_mul]; exact hA₂_u.mul (hA₁_u.mul hXu), ?_⟩
  have hstep : (g₂ * gCongr A₁ hA₁_u * g₀).val * L = g₂.val * ((gCongr A₁ hA₁_u).val * L₁) := by
    change ((g₂.val * (gCongr A₁ hA₁_u).val) * g₀.val) * L = g₂.val * ((gCongr A₁ hA₁_u).val * (g₀.val * L))
    simp only [Matrix.mul_assoc]
  rw [hstep]
  calc g₂.val * ((gCongr A₁ hA₁_u).val * L₁)
      = g₂.val * ((gCongr A₁ hA₁_u).val * (graphFrame U * Matrix.toRows₁ L₁)) := by conv_lhs => rw [hL₁]
    _ = g₂.val * (graphFrame U₁ * (A₁ * Matrix.toRows₁ L₁)) := by
          rw [← Matrix.mul_assoc (gCongr A₁ hA₁_u).val, gCongr_mul_graphFrame, Matrix.mul_assoc]
    _ = (gCongr A₂ hA₂_u).val * (((gTranslate T₂ hT₂).val * graphFrame U₁) * (A₁ * Matrix.toRows₁ L₁)) := by
          change ((gCongr A₂ hA₂_u).val * (gTranslate T₂ hT₂).val) * (graphFrame U₁ * (A₁ * Matrix.toRows₁ L₁)) = _
          simp only [Matrix.mul_assoc]
    _ = graphFrame dfModRefMat * (A₂ * (A₁ * Matrix.toRows₁ L₁)) := by
          rw [gTranslate_mul_graphFrame, ← Matrix.mul_assoc (gCongr A₂ hA₂_u).val,
            gCongr_mul_graphFrame, hU₂_eq, Matrix.mul_assoc]

end ModifiedHeavenly

end Sma4D
