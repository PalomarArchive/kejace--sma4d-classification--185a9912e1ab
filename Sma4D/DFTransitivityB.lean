module

public import Sma4D.Defs
public import Sma4D.SymplecticCharts
public import Sma4D.DFTransitivityA
import Sma4D.GTInvariance
import Sma4D.Prolongation

/-!
# Global `Sp(8, K)`-transitivity on `X^{nd}` for Doubrov–Ferapontov equations (Part B)

Proves elementary global `Sp(8, K)`-transitivity on `X_F^{nd}` for:
- `dfFirstHeavenly` (4): `L_{0145} - L_{0123} = 0`,
- `dfSecondHeavenly` (2): `L_{0143} + L_{0125} + L_{4523} = 0`.
-/

@[expose] public section

namespace Sma4D

open Matrix
open scoped BigOperators

/-! ## Shared block-reduction helpers for singular `X` -/

section SingularReduction

variable {K : Type*} [Field K]

/-- Helper: determinant of a block upper-triangular `4 × 4` matrix `block4 P Q 0 R`. -/
theorem block4_det_upper (P Q R : Mat2 K) : (block4 P Q 0 R).det = P.det * R.det := by
  simp only [block4, det_fin_four, Matrix.det_fin_two, Matrix.of_apply, Matrix.zero_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Fin.zero_eta, Fin.mk_one]
  ring

/-- Helper: product of two block-diagonal `4 × 4` matrices. -/
theorem block4_mul_diag (P₁ P₂ Q₁ Q₂ : Mat2 K) :
    block4 P₁ 0 0 P₂ * block4 Q₁ 0 0 Q₂ = block4 (P₁ * Q₁) 0 0 (P₂ * Q₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

/-- Helper: `block4 1 0 0 1 = 1`. -/
theorem block4_one : block4 (1 : Mat2 K) 0 0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4]

/-- An element of `Stab_{Sp(8, K)}(X_F)` maps nondegenerate points to nondegenerate points. -/
theorem isNondegenPoint_of_stab [CharZero K] {F : Frame4 K → K} (_hF : IsPluckerForm F)
    {g : symplecticGroup (Fin 4) K} (hg : InSpStab F g) {L : Frame4 K}
    (hnd : IsNondegenPoint F L) : IsNondegenPoint F (g.val * L) := by
  rcases hg with ⟨c, hc, hrel⟩
  exact (isNondegenPoint_spPullback g).mp ((isNondegenPoint_scale hc hrel).mpr hnd)

/-- Given `(a, b) ≠ (0, 0)`, there exists `Q ∈ SL₂(K)` whose **second** row is `(a, b)`. -/
theorem exists_sl2_second_row {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ Q : Mat2 K, Q.det = 1 ∧ Q 1 0 = a ∧ Q 1 1 = b := by
  by_cases ha : a ≠ 0
  · exact ⟨!![0, -a⁻¹; a, b], by simp [Matrix.det_fin_two, inv_mul_cancel₀ ha], rfl, rfl⟩
  · push Not at ha
    have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
    exact ⟨!![b⁻¹, 0; 0, b], by simp [Matrix.det_fin_two, inv_mul_cancel₀ hb], ha.symm, rfl⟩

/-- Explicit inverse formula `(gPartialLeg S)⁻¹ = fromBlocks D (-E) E D`. -/
theorem gPartialLeg_inv_val (S : Finset (Fin 4)) :
    (gPartialLeg S (K := K))⁻¹.val = Matrix.fromBlocks
      (Matrix.diagonal fun i : Fin 4 ↦ if i ∈ S then (0 : K) else 1)
      (-(Matrix.diagonal fun i : Fin 4 ↦ if i ∈ S then (1 : K) else 0))
      (Matrix.diagonal fun i : Fin 4 ↦ if i ∈ S then (1 : K) else 0)
      (Matrix.diagonal fun i : Fin 4 ↦ if i ∈ S then (0 : K) else 1) := by
  set D : Mat4 K := Matrix.diagonal fun i : Fin 4 ↦ if i ∈ S then (0 : K) else 1
  set E : Mat4 K := Matrix.diagonal fun i : Fin 4 ↦ if i ∈ S then (1 : K) else 0
  have hDE : D * E = 0 := by
    ext a b; by_cases h : a = b
    · subst h; by_cases hs : a ∈ S <;> simp [D, E, hs]
    · simp [D, E, h]
  have hED : E * D = 0 := by
    ext a b; by_cases h : a = b
    · subst h; by_cases hs : a ∈ S <;> simp [D, E, hs]
    · simp [D, E, h]
  have hD2E2 : D * D + E * E = 1 := by
    ext a b; by_cases h : a = b
    · subst h; by_cases hs : a ∈ S <;> simp [D, E, hs]
    · simp [D, E, h]
  have h1 : (gPartialLeg S (K := K)).val * Matrix.fromBlocks D (-E) E D = 1 := by
    change Matrix.fromBlocks D E (-E) D * Matrix.fromBlocks D (-E) E D = 1
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul, neg_neg, hDE, hED,
      neg_zero, add_zero, hD2E2]
    have : E * E + D * D = 1 := by rw [add_comm, hD2E2]
    rw [this]; exact Matrix.fromBlocks_one
  have h2 : (gPartialLeg S (K := K))⁻¹.val * (gPartialLeg S (K := K)).val = 1 := by
    change ((gPartialLeg S (K := K))⁻¹ * gPartialLeg S (K := K)).val = 1
    rw [inv_mul_cancel]; rfl
  calc (gPartialLeg S (K := K))⁻¹.val = (gPartialLeg S (K := K))⁻¹.val * 1 := (Matrix.mul_one _).symm
    _ = ((gPartialLeg S (K := K))⁻¹.val * (gPartialLeg S (K := K)).val) * _ := by
          rw [← h1, Matrix.mul_assoc]
    _ = _ := by rw [h2, Matrix.one_mul]

/-- Any two rows `r₀, r₁ : Fin 4 → K` are either linearly dependent, or admit an invertible
`A : Mat4 K` such that `![r₀, r₁] * A = [[1,0,0,0], [0,1,0,0]]`. -/
theorem top2_dependent_or_col_reduce (X : Mat4 K) :
    (∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ j : Fin 4, a * X 0 j + b * X 1 j = 0) ∨
    (∃ A : Mat4 K, IsUnit A.det ∧
      (∀ j : Fin 4, (X * A) 0 j = if j = 0 then 1 else 0) ∧
      (∀ j : Fin 4, (X * A) 1 j = if j = 1 then 1 else 0)) := by
  by_cases hdep : ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ j : Fin 4, a * X 0 j + b * X 1 j = 0
  · exact Or.inl hdep
  · right
    have hex_minor : ∃ c₀ c₁ : Fin 4, X 0 c₀ * X 1 c₁ - X 0 c₁ * X 1 c₀ ≠ 0 := by
      by_contra hall; push Not at hall
      by_cases h0z : ∀ j : Fin 4, X 0 j = 0
      · exact hdep ⟨1, 0, Or.inl one_ne_zero, fun j ↦ by simp [h0z j]⟩
      · push Not at h0z; obtain ⟨c₀, hc₀⟩ := h0z
        exact hdep ⟨-X 1 c₀, X 0 c₀, Or.inr hc₀, fun j ↦ by
          have := hall c₀ j; linear_combination this⟩
    obtain ⟨c₀, c₁, hdet2⟩ := hex_minor
    have hcne : c₀ ≠ c₁ := fun h ↦ hdet2 (by rw [h]; ring)
    have hperm : ∃ σ : Equiv.Perm (Fin 4), σ 0 = c₀ ∧ σ 1 = c₁ := by
      let τ₀ := Equiv.swap (0 : Fin 4) c₀
      have hτ₀0 : τ₀ 0 = c₀ := Equiv.swap_apply_left 0 c₀
      have hτ₀_ne : τ₀.symm c₁ ≠ 0 := fun h ↦ hcne (by
        have := congrArg τ₀ h; simpa [hτ₀0] using this.symm)
      let τ₁ := Equiv.swap (1 : Fin 4) (τ₀.symm c₁)
      refine ⟨τ₀ * τ₁, ?_, ?_⟩
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        have h10 : (0 : Fin 4) ≠ 1 := by decide
        rw [Equiv.swap_apply_of_ne_of_ne h10 hτ₀_ne.symm, hτ₀0]
      · rw [Equiv.Perm.coe_mul, Function.comp_apply,
          show τ₁ 1 = τ₀.symm c₁ from Equiv.swap_apply_left _ _, Equiv.apply_symm_apply]
    obtain ⟨σ, hσ0, hσ1⟩ := hperm
    let Pσ : Mat4 K := Matrix.of fun i j ↦ if i = σ j then 1 else 0
    have hPσ_det : IsUnit Pσ.det := by
      have hmul : Pσ * (Matrix.of fun i j ↦ if i = σ.symm j then (1 : K) else 0) = 1 := by
        ext i j; simp only [Pσ, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (σ.symm i)]
        · simp [Equiv.apply_symm_apply]
        · intro k _ hk; have : i ≠ σ k := fun h ↦ hk ((Equiv.symm_apply_eq σ).mpr h).symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hdm : Pσ.det * (Matrix.of fun i j ↦ if i = σ.symm j then (1 : K) else 0).det = 1 := by
        rw [← Matrix.det_mul, hmul, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdm)
    set Y := X * Pσ
    have hY_entry : ∀ i j : Fin 4, Y i j = X i (σ j) := fun i j ↦ by
      simp only [Y, Pσ, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (σ j)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    set M0 : Mat2 K := !![Y 0 0, Y 0 1; Y 1 0, Y 1 1]
    have hM0_det : M0.det ≠ 0 := by
      simpa [M0, Matrix.det_fin_two, hY_entry, hσ0, hσ1] using hdet2
    have hM0_u : IsUnit M0.det := isUnit_iff_ne_zero.mpr hM0_det
    set M1 : Mat2 K := !![Y 0 2, Y 0 3; Y 1 2, Y 1 3]
    let B : Mat4 K := block4 M0⁻¹ (-(M0⁻¹ * M1)) 0 1
    have hB_det : IsUnit B.det := by
      have hd : B.det = M0⁻¹.det := by
        simpa [B, Matrix.det_one, mul_one] using block4_det_upper M0⁻¹ (-(M0⁻¹ * M1)) 1
      have hinv : M0.det * M0⁻¹.det = 1 := by
        rw [← Matrix.det_mul, Matrix.mul_nonsing_inv M0 hM0_u, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (by rw [hd]; exact right_ne_zero_of_mul_eq_one hinv)
    have hM0_inv : M0 * M0⁻¹ = 1 := Matrix.mul_nonsing_inv M0 hM0_u
    have h00 : Y 0 0 * M0⁻¹ 0 0 + Y 0 1 * M0⁻¹ 1 0 = 1 := by
      simpa [M0, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hM0_inv 0) 0
    have h01 : Y 0 0 * M0⁻¹ 0 1 + Y 0 1 * M0⁻¹ 1 1 = 0 := by
      simpa [M0, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hM0_inv 0) 1
    have h10 : Y 1 0 * M0⁻¹ 0 0 + Y 1 1 * M0⁻¹ 1 0 = 0 := by
      simpa [M0, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hM0_inv 1) 0
    have h11 : Y 1 0 * M0⁻¹ 0 1 + Y 1 1 * M0⁻¹ 1 1 = 1 := by
      simpa [M0, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hM0_inv 1) 1
    refine ⟨Pσ * B, by rw [Matrix.det_mul]; exact hPσ_det.mul hB_det, ?_, ?_⟩
    · intro j; rw [← Matrix.mul_assoc]
      change (Y * B) 0 j = if j = 0 then 1 else 0
      fin_cases j
      · simpa [B, block4, Matrix.mul_apply, Fin.sum_univ_four] using h00
      · simpa [B, block4, Matrix.mul_apply, Fin.sum_univ_four] using h01
      · simp [B, M1, block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
        linear_combination -Y 0 2 * h00 - Y 1 2 * h01
      · simp [B, M1, block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
        linear_combination -Y 0 3 * h00 - Y 1 3 * h01
    · intro j; rw [← Matrix.mul_assoc]
      change (Y * B) 1 j = if j = 1 then 1 else 0
      fin_cases j
      · simpa [B, block4, Matrix.mul_apply, Fin.sum_univ_four] using h10
      · simpa [B, block4, Matrix.mul_apply, Fin.sum_univ_four] using h11
      · simp [B, M1, block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
        linear_combination -Y 0 2 * h10 - Y 1 2 * h11
      · simp [B, M1, block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
        linear_combination -Y 0 3 * h10 - Y 1 3 * h11

/-- If a Lagrangian frame `L` has top block `X = [[1,0,0,0],[0,1,0,0],[*,*,1,0],[*,*,0,0]]`,
then `gPartialLeg {3} * L = graphFrame U * C` with `U 3 3 = 0`. -/
theorem chart_S3_of_reduced_rank3 {L : Frame4 K} (hL : IsLagrangian L)
    (hX0 : ∀ j : Fin 4, Matrix.toRows₁ L 0 j = if j = 0 then 1 else 0)
    (hX1 : ∀ j : Fin 4, Matrix.toRows₁ L 1 j = if j = 1 then 1 else 0)
    (hX22 : Matrix.toRows₁ L 2 2 = 1) (hX23 : Matrix.toRows₁ L 2 3 = 0)
    (hX32 : Matrix.toRows₁ L 3 2 = 0) (hX33 : Matrix.toRows₁ L 3 3 = 0) :
    ∃ U C : Mat4 K, U.IsSymm ∧ IsUnit C.det ∧
      (gPartialLeg ({3} : Finset (Fin 4))).val * L = graphFrame U * C ∧ U 3 3 = 0 := by
  set X := Matrix.toRows₁ L
  set Y := Matrix.toRows₂ L
  have hsymp : X.transpose * Y = Y.transpose * X := by
    have h := hL.2; rw [frame_symp_form] at h; exact (sub_eq_zero.mp h).symm
  have hY33_ne : Y 3 3 ≠ 0 := by
    intro hY33
    have hc2 : Y 2 3 = 0 := by
      have h := congrFun (congrFun hsymp 2) 3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        hX0, hX1, hX22, hX23, hX32, hX33] at h
      simpa using h
    have hc0 : Y 0 3 = 0 := by
      have h := congrFun (congrFun hsymp 0) 3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        hX0, hX1, hX23, hX33, hc2, hY33] at h
      simpa using h
    have hc1 : Y 1 3 = 0 := by
      have h := congrFun (congrFun hsymp 1) 3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        hX0, hX1, hX23, hX33, hc2, hY33] at h
      simpa using h
    have hkill : L.mulVec ![0, 0, 0, 1] = 0 := by
      ext (i | i) <;> fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · exact hX0 3
      · exact hX1 3
      · exact hX23
      · exact hX33
      · exact hc0
      · exact hc1
      · exact hc2
      · exact hY33
    have h0eq : (![0, 0, 0, 1] : Vec4 K) = 0 := hL.1 (by rw [hkill, Matrix.mulVec_zero])
    exact one_ne_zero (congrFun h0eq 3)
  let L' := (gPartialLeg ({3} : Finset (Fin 4))).val * L
  have hL'_rows : L' = Matrix.fromRows
      (Matrix.of fun i j ↦ if i = 3 then Y 3 j else X i j)
      (Matrix.of fun i j ↦ if i = 3 then -X 3 j else Y i j) := by
    change Matrix.fromBlocks _ _ _ _ * L = _
    conv_lhs => rw [← fromRows_toRows L]
    rw [fromBlocks_mul_fromRows]
    congr 1 <;> (ext i j; fin_cases i <;> simp [Matrix.diagonal_mul, X, Y])
  set C := Matrix.toRows₁ L'
  have hC_det : C.det = Y 3 3 := by
    have hCeq : C = !![1, 0, 0, 0; 0, 1, 0, 0; X 2 0, X 2 1, 1, 0; Y 3 0, Y 3 1, Y 3 2, Y 3 3] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [C, hL'_rows, hX0, hX1, hX22, hX23]
    rw [hCeq, det_fin_four]; simp
  have hC_u : IsUnit C.det := isUnit_iff_ne_zero.mpr (by rw [hC_det]; exact hY33_ne)
  obtain ⟨hU, heq⟩ := lagrangian_eq_graphFrame_mul (isLagrangian_mul_sp _ hL) hC_u
  set U := Matrix.toRows₂ L' * C⁻¹
  refine ⟨U, C, hU, hC_u, heq, ?_⟩
  have hC_col3 : C.mulVec ![0, 0, 0, (Y 3 3)⁻¹] = ![0, 0, 0, 1] := by
    ext i; fin_cases i <;>
      simp [C, hL'_rows, hX0, hX1, hX22, hX23, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        mul_inv_cancel₀ hY33_ne]
  have hCinv_col3 : ∀ k : Fin 4, C⁻¹ k 3 = if k = 3 then (Y 3 3)⁻¹ else 0 := by
    have h1 := congrArg (C⁻¹.mulVec) hC_col3
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C hC_u, Matrix.one_mulVec] at h1
    intro k; have hk := congrFun h1 k
    fin_cases k <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using hk.symm
  simp only [U, Matrix.mul_apply, Fin.sum_univ_four, hCinv_col3, hL'_rows, Matrix.toRows₂_fromRows,
    Matrix.of_apply, ↓reduceIte, hX33, neg_zero]
  simp

/-- If a Lagrangian frame `L` has top block `X = [[1,0,0,0],[0,1,0,0],[*,*,0,0],[*,*,0,0]]`,
then `gPartialLeg {2, 3} * L = graphFrame U * C` with `U 2 2 = U 2 3 = U 3 3 = 0`. -/
theorem chart_S23_of_reduced_rank2 {L : Frame4 K} (hL : IsLagrangian L)
    (hX0 : ∀ j : Fin 4, Matrix.toRows₁ L 0 j = if j = 0 then 1 else 0)
    (hX1 : ∀ j : Fin 4, Matrix.toRows₁ L 1 j = if j = 1 then 1 else 0)
    (hX22 : Matrix.toRows₁ L 2 2 = 0) (hX23 : Matrix.toRows₁ L 2 3 = 0)
    (hX32 : Matrix.toRows₁ L 3 2 = 0) (hX33 : Matrix.toRows₁ L 3 3 = 0) :
    ∃ U C : Mat4 K, U.IsSymm ∧ IsUnit C.det ∧
      (gPartialLeg ({2, 3} : Finset (Fin 4))).val * L = graphFrame U * C ∧
      U 2 2 = 0 ∧ U 2 3 = 0 ∧ U 3 3 = 0 := by
  set X := Matrix.toRows₁ L
  set Y := Matrix.toRows₂ L
  have hsymp : X.transpose * Y = Y.transpose * X := by
    have h := hL.2; rw [frame_symp_form] at h; exact (sub_eq_zero.mp h).symm
  set Y22 : Mat2 K := !![Y 2 2, Y 2 3; Y 3 2, Y 3 3]
  have hY22_det : Y22.det ≠ 0 := by
    intro hdet0
    have hninj : ¬ Function.Injective Y22.mulVec := fun hinj ↦
      (isUnit_det_of_injective_mulVec hinj).ne_zero hdet0
    have hv : ∃ w : Vec2 K, w ≠ 0 ∧ Y22.mulVec w = 0 := by
      by_contra hall; push Not at hall
      apply hninj; intro a b hab; by_contra hne
      exact hall (a - b) (sub_ne_zero.mpr hne) (by rw [Matrix.mulVec_sub, hab, sub_self])
    obtain ⟨w, hw0, hYw⟩ := hv
    have hw2 : Y 2 2 * w 0 + Y 2 3 * w 1 = 0 := by
      simpa [Y22, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hYw 0
    have hw3 : Y 3 2 * w 0 + Y 3 3 * w 1 = 0 := by
      simpa [Y22, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hYw 1
    have hrel02 : Y 0 2 + X 2 0 * Y 2 2 + X 3 0 * Y 3 2 = 0 := by
      have h := congrFun (congrFun hsymp 0) 2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        X, hX0, hX1, hX22, hX32, ite_true, ite_false, Fin.reduceEq,
        one_mul, zero_mul, add_zero] at h; linear_combination h
    have hrel03 : Y 0 3 + X 2 0 * Y 2 3 + X 3 0 * Y 3 3 = 0 := by
      have h := congrFun (congrFun hsymp 0) 3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        X, hX0, hX1, hX23, hX33, ite_true, ite_false, Fin.reduceEq,
        one_mul, zero_mul, add_zero] at h; linear_combination h
    have hrel12 : Y 1 2 + X 2 1 * Y 2 2 + X 3 1 * Y 3 2 = 0 := by
      have h := congrFun (congrFun hsymp 1) 2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        X, hX0, hX1, hX22, hX32, ite_true, ite_false, Fin.reduceEq,
        one_mul, zero_mul, zero_add] at h; linear_combination h
    have hrel13 : Y 1 3 + X 2 1 * Y 2 3 + X 3 1 * Y 3 3 = 0 := by
      have h := congrFun (congrFun hsymp 1) 3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        X, hX0, hX1, hX23, hX33, ite_true, ite_false, Fin.reduceEq,
        one_mul, zero_mul, zero_add] at h; linear_combination h
    have hkill : L.mulVec ![0, 0, w 0, w 1] = 0 := by
      ext (i | i) <;> fin_cases i <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
          mul_zero, zero_add, add_zero]
      · exact show X 0 2 * w 0 + X 0 3 * w 1 = 0 by simp [hX0]
      · exact show X 1 2 * w 0 + X 1 3 * w 1 = 0 by simp [hX1]
      · exact show X 2 2 * w 0 + X 2 3 * w 1 = 0 by simp [hX22, hX23]
      · exact show X 3 2 * w 0 + X 3 3 * w 1 = 0 by simp [hX32, hX33]
      · exact show Y 0 2 * w 0 + Y 0 3 * w 1 = 0 by
          linear_combination w 0 * hrel02 + w 1 * hrel03 - X 2 0 * hw2 - X 3 0 * hw3
      · exact show Y 1 2 * w 0 + Y 1 3 * w 1 = 0 by
          linear_combination w 0 * hrel12 + w 1 * hrel13 - X 2 1 * hw2 - X 3 1 * hw3
      · exact hw2
      · exact hw3
    have h0eq : (![0, 0, w 0, w 1] : Vec4 K) = 0 := hL.1 (by rw [hkill, Matrix.mulVec_zero])
    exact hw0 (by ext k; fin_cases k
                  · exact congrFun h0eq 2
                  · exact congrFun h0eq 3)
  let L' := (gPartialLeg ({2, 3} : Finset (Fin 4))).val * L
  have hL'_rows : L' = Matrix.fromRows
      (Matrix.of fun i j ↦ if i = 2 ∨ i = 3 then Y i j else X i j)
      (Matrix.of fun i j ↦ if i = 2 ∨ i = 3 then -X i j else Y i j) := by
    change Matrix.fromBlocks _ _ _ _ * L = _
    conv_lhs => rw [← fromRows_toRows L]
    rw [fromBlocks_mul_fromRows]
    congr 1 <;> (ext i j; fin_cases i <;> simp [Matrix.diagonal_mul, X, Y])
  set C := Matrix.toRows₁ L'
  have hC_det : C.det = Y22.det := by
    have hCeq : C = !![1, 0, 0, 0; 0, 1, 0, 0;
                       Y 2 0, Y 2 1, Y 2 2, Y 2 3; Y 3 0, Y 3 1, Y 3 2, Y 3 3] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [C, hL'_rows, hX0, hX1]
    rw [hCeq, det_fin_four, show Y22.det = Y 2 2 * Y 3 3 - Y 2 3 * Y 3 2 from by
      simp [Y22, Matrix.det_fin_two]]
    simp
  have hC_u : IsUnit C.det := isUnit_iff_ne_zero.mpr (by rw [hC_det]; exact hY22_det)
  obtain ⟨hU, heq⟩ := lagrangian_eq_graphFrame_mul (isLagrangian_mul_sp _ hL) hC_u
  set U := Matrix.toRows₂ L' * C⁻¹
  have hCinv_top : ∀ i : Fin 4, i = 0 ∨ i = 1 → ∀ j : Fin 4, j = 2 ∨ j = 3 → C⁻¹ i j = 0 := by
    intro i hi j hj
    have hmul : (C * C⁻¹) i j = 0 := by
      rw [Matrix.mul_nonsing_inv C hC_u, Matrix.one_apply_ne]
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
    rcases hi with rfl | rfl
    · simpa [C, hL'_rows, hX0, Matrix.mul_apply, Fin.sum_univ_four] using hmul
    · simpa [C, hL'_rows, hX1, Matrix.mul_apply, Fin.sum_univ_four] using hmul
  have hU_zero : ∀ i j : Fin 4, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) → U i j = 0 := by
    intro i j hi hj
    simp only [U, Matrix.mul_apply, Fin.sum_univ_four,
      hCinv_top 0 (Or.inl rfl) j hj, hCinv_top 1 (Or.inr rfl) j hj, mul_zero, zero_add]
    rcases hi with rfl | rfl
    · simp [hL'_rows, hX22, hX23]
    · simp [hL'_rows, hX32, hX33]
  exact ⟨U, C, hU, hC_u, heq, hU_zero 2 2 (Or.inl rfl) (Or.inl rfl),
    hU_zero 2 3 (Or.inl rfl) (Or.inr rfl), hU_zero 3 3 (Or.inr rfl) (Or.inr rfl)⟩

end SingularReduction

/-! ## 3. First heavenly equation (`dfFirstHeavenly`): global transitivity -/

section FirstHeavenly

variable {K : Type*} [Field K] [CharZero K]

/-- `gCongr (block4 P₁ 0 0 P₂)` with `det P₁ * det P₂ = 1` preserves `dfFirstHeavenly` identically. -/
private theorem gCongr_block_mem_stab_df1 (P₁ P₂ : Mat2 K) (hP : P₁.det * P₂.det = 1) :
    let A := block4 P₁ 0 0 P₂
    ∃ hA : IsUnit A.det, InSpStab dfFirstHeavenly (gCongr A hA) := by
  intro A
  have hP1 : IsUnit P₁.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hP)
  have hP2 : IsUnit P₂.det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hP)
  have hAdet : A.det = 1 := by
    have : A.det = P₁.det * P₂.det := by
      simp [A, block4, det_fin_four, Matrix.det_fin_two]; ring
    rw [this, hP]
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (by rw [hAdet]; exact one_ne_zero)
  refine ⟨hA, 1, one_ne_zero, fun L _ ↦ ?_⟩
  rw [one_mul]
  have hAinv : A⁻¹ = block4 P₁⁻¹ 0 0 P₂⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [block4_mul_diag, Matrix.mul_nonsing_inv P₁ hP1, Matrix.mul_nonsing_inv P₂ hP2, block4_one]
  have hP1inv_det : P₁⁻¹.det = P₁.det⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv P₁ hP1, Matrix.det_one])
  simp only [dfFirstHeavenly, frameMinor]
  have hm1 : (((gCongr A hA).val * L).submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id).det =
      (L.submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id).det := by
    have hmul : ((gCongr A hA).val * L).submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id =
        block4 P₁ 0 0 P₁⁻¹.transpose * L.submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id := by
      have hg : (gCongr A hA).val = Matrix.fromBlocks A 0 0 (block4 P₁⁻¹ 0 0 P₂⁻¹).transpose := by
        change Matrix.fromBlocks A 0 0 A⁻¹.transpose = _; rw [hAinv]
      rw [hg]; ext i j; fin_cases i <;>
        simp [A, block4, rowIdx, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_four, Matrix.transpose_apply]
    rw [hmul, Matrix.det_mul]
    have hd : (block4 P₁ 0 0 P₁⁻¹.transpose).det = 1 := by
      rw [block4_det_upper, Matrix.det_transpose, hP1inv_det, mul_inv_cancel₀ hP1.ne_zero]
    rw [hd, one_mul]
  have hm2 : (((gCongr A hA).val * L).submatrix (fun i ↦ rowIdx (![0, 1, 2, 3] i)) id).det =
      (L.submatrix (fun i ↦ rowIdx (![0, 1, 2, 3] i)) id).det := by
    have hmul : ((gCongr A hA).val * L).submatrix (fun i ↦ rowIdx (![0, 1, 2, 3] i)) id =
        A * L.submatrix (fun i ↦ rowIdx (![0, 1, 2, 3] i)) id := by
      ext i j; fin_cases i <;>
        simp [gCongr, rowIdx, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four]
    rw [hmul, Matrix.det_mul, hAdet, one_mul]
  rw [hm1, hm2]

/-- Block-diagonal translations `gTranslate (block4 T₁ 0 0 T₂)` preserve `dfFirstHeavenly`. -/
private theorem gTranslate_block_mem_stab_df1 (T₁ T₂ : Mat2 K) (hT₁ : T₁.IsSymm) (hT₂ : T₂.IsSymm) :
    let T := block4 T₁ 0 0 T₂
    ∃ hT : T.IsSymm, InSpStab dfFirstHeavenly (gTranslate T hT) := by
  intro T
  have hT : T.IsSymm := by
    have h1 : T₁ 1 0 = T₁ 0 1 := congrFun (congrFun hT₁ 0) 1
    have h2 : T₂ 1 0 = T₂ 0 1 := congrFun (congrFun hT₂ 0) 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, block4, h1, h2]
  refine ⟨hT, 1, one_ne_zero, fun L _ ↦ ?_⟩
  rw [one_mul]
  simp only [dfFirstHeavenly, frameMinor]
  have hm1 : (((gTranslate T hT).val * L).submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id).det =
      (L.submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id).det := by
    have hmul : ((gTranslate T hT).val * L).submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id =
        block4 1 0 T₁ 1 * L.submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id := by
      ext i j; fin_cases i <;>
        simp [gTranslate, T, block4, rowIdx, Matrix.mul_apply, Fintype.sum_sum_type,
          Fin.sum_univ_four]
    rw [hmul, Matrix.det_mul]
    have hd : (block4 (1 : Mat2 K) 0 T₁ 1).det = 1 := by simp [block4, det_fin_four]
    rw [hd, one_mul]
  have hm2 : (((gTranslate T hT).val * L).submatrix (fun i ↦ rowIdx (![0, 1, 2, 3] i)) id).det =
      (L.submatrix (fun i ↦ rowIdx (![0, 1, 2, 3] i)) id).det := by
    congr 1; ext i j; fin_cases i <;>
      simp [gTranslate, rowIdx, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four]
  rw [hm1, hm2]

/-- Every nondegenerate point of `dfFirstHeavenly` has `det(toRows₁ L) ≠ 0`. -/
private theorem dfFirstHeavenly_det_toRows1_ne_zero {L : Frame4 K}
    (hnd : IsNondegenPoint dfFirstHeavenly L) :
    (Matrix.toRows₁ L).det ≠ 0 := by
  intro hdet0
  rcases top2_dependent_or_col_reduce (Matrix.toRows₁ L) with
    ⟨a, b, hab, hrowdep⟩ | ⟨A, hA, hXA0, hXA1⟩
  · obtain ⟨P₁, hP₁det, hP₁0, hP₁1⟩ := exists_sl2_first_row hab
    obtain ⟨hB, hBstab⟩ := gCongr_block_mem_stab_df1 P₁ 1 (by simp [hP₁det])
    set gB := gCongr (block4 P₁ 0 0 1) hB
    set L' := gB.val * L
    have hnd' : IsNondegenPoint dfFirstHeavenly L' := by
      rcases hBstab with ⟨c, hc, hrel⟩
      exact (isNondegenPoint_spPullback gB).mp ((isNondegenPoint_scale hc hrel).mpr hnd)
    have hL'_row0 : ∀ j : Fin 4, Matrix.toRows₁ L' 0 j = 0 := fun j ↦ by
      have hmul : L' = Matrix.fromRows (block4 P₁ 0 0 1 * Matrix.toRows₁ L)
          ((block4 P₁ 0 0 1)⁻¹.transpose * Matrix.toRows₂ L) := by
        change Matrix.fromBlocks (block4 P₁ 0 0 1) 0 0 _ * L = _
        conv_lhs => rw [← fromRows_toRows L]
        rw [fromBlocks_mul_fromRows]; simp
      rw [hmul, Matrix.toRows₁_fromRows]
      simp only [Matrix.mul_apply, Fin.sum_univ_four, block4, Matrix.of_apply, Fin.val_zero,
        Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, Nat.reduceLT, ↓reduceDIte,
        Fin.zero_eta, Fin.mk_one, Matrix.zero_apply, zero_mul, add_zero, hP₁0, hP₁1]
      exact hrowdep j
    obtain ⟨S, U, C, hU, hC, hchart, _⟩ := exists_partialLeg_graphFrame hnd'.1
    have ⟨h0S, hU0⟩ := row0_zero_in_partialLeg_chart hL'_row0 hC hchart
    have ⟨_, hdetG⟩ := symbolMat_det_ne_zero_in_chart isPluckerForm_dfFirstHeavenly hnd' hU hC hchart
    have hval0 : ∀ V : Mat4 K, (∀ j : Fin 4, V 0 j = 0) →
        spPullback (gPartialLeg S)⁻¹ dfFirstHeavenly (graphFrame V) = 0 := by
      intro V hV0
      have hrow0_inv : ∀ j : Fin 4, ((gPartialLeg (K := K) S)⁻¹.val * graphFrame V) (Sum.inl 0) j = 0 := fun j ↦ by
        have hm : (gPartialLeg (K := K) S)⁻¹.val * graphFrame V =
            Matrix.fromRows
              ((Matrix.diagonal fun i : Fin 4 ↦ if i ∈ S then (0 : K) else 1) * 1 +
                (-(Matrix.diagonal fun i : Fin 4 ↦ if i ∈ S then (1 : K) else 0)) * V)
              ((Matrix.diagonal fun i : Fin 4 ↦ if i ∈ S then (1 : K) else 0) * 1 +
                (Matrix.diagonal fun i : Fin 4 ↦ if i ∈ S then (0 : K) else 1) * V) := by
          rw [gPartialLeg_inv_val, graphFrame, fromBlocks_mul_fromRows]
        rw [hm, Matrix.fromRows_apply_inl]
        simp [Matrix.diagonal_mul, Matrix.diagonal_apply, h0S, hV0 j]
      simp only [spPullback, dfFirstHeavenly, frameMinor]
      have hz1 : (((gPartialLeg S)⁻¹.val * graphFrame V).submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id).det = 0 :=
        Matrix.det_eq_zero_of_row_eq_zero 0 (fun j ↦ by simpa [rowIdx] using hrow0_inv j)
      have hz2 : (((gPartialLeg S)⁻¹.val * graphFrame V).submatrix (fun i ↦ rowIdx (![0, 1, 2, 3] i)) id).det = 0 :=
        Matrix.det_eq_zero_of_row_eq_zero 0 (fun j ↦ by simpa [rowIdx] using hrow0_inv j)
      rw [hz1, hz2, sub_self]
    set G := symbolMat (affineEval (spPullback (gPartialLeg S)⁻¹ dfFirstHeavenly)) U
    have hG0 : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → G i j = 0 := fun i j hi hj ↦ by
      have hsym0 : ∀ k : Fin 4, symBasis (K := K) i j 0 k = 0 := fun k ↦ by
        simp [symBasis, Matrix.single, hi, hj]
      have hev : ∀ t : K, affineEval (spPullback (gPartialLeg S)⁻¹ dfFirstHeavenly)
          (U + t • symBasis i j) = 0 := fun t ↦ hval0 _ (fun k ↦ by simp [hU0 k, hsym0 k])
      have hev_sub : ∀ t : K, affineEval (spPullback (gPartialLeg S)⁻¹ dfFirstHeavenly)
          (U - t • symBasis i j) = 0 := fun t ↦ by rw [sub_eq_add_neg, ← neg_smul]; exact hev (-t)
      have h1 := hev 1; rw [one_smul] at h1
      have hm1 := hev_sub 1; rw [one_smul] at hm1
      simp only [G, symbolMat, Matrix.of_apply, deriv1, h1, hm1, hev 2, hev_sub 2]
      ring
    exact hdetG (by
      rw [det_fin_four]
      simp [hG0 1 1 (by decide) (by decide), hG0 1 2 (by decide) (by decide),
        hG0 1 3 (by decide) (by decide), hG0 2 1 (by decide) (by decide),
        hG0 2 2 (by decide) (by decide), hG0 2 3 (by decide) (by decide),
        hG0 3 1 (by decide) (by decide), hG0 3 2 (by decide) (by decide),
        hG0 3 3 (by decide) (by decide)])
  · set L₁ := L * A
    have hL₁_lag : IsLagrangian L₁ := isLagrangian_mul_right hnd.1 hA
    have hX₁_eq : Matrix.toRows₁ L₁ = Matrix.toRows₁ L * A := by
      ext i j; simp [L₁, Matrix.toRows₁, Matrix.mul_apply]
    have hX₁0 : ∀ j : Fin 4, Matrix.toRows₁ L₁ 0 j = if j = 0 then 1 else 0 := fun j ↦ by
      rw [hX₁_eq]; exact hXA0 j
    have hX₁1 : ∀ j : Fin 4, Matrix.toRows₁ L₁ 1 j = if j = 1 then 1 else 0 := fun j ↦ by
      rw [hX₁_eq]; exact hXA1 j
    set B₂₂ : Mat2 K := !![Matrix.toRows₁ L₁ 2 2, Matrix.toRows₁ L₁ 2 3;
                           Matrix.toRows₁ L₁ 3 2, Matrix.toRows₁ L₁ 3 3]
    have hB₂₂_det : B₂₂.det = 0 := by
      have hd : (Matrix.toRows₁ L₁).det = B₂₂.det := by
        have hM : Matrix.toRows₁ L₁ = !![1, 0, 0, 0; 0, 1, 0, 0;
            Matrix.toRows₁ L₁ 2 0, Matrix.toRows₁ L₁ 2 1, Matrix.toRows₁ L₁ 2 2, Matrix.toRows₁ L₁ 2 3;
            Matrix.toRows₁ L₁ 3 0, Matrix.toRows₁ L₁ 3 1, Matrix.toRows₁ L₁ 3 2, Matrix.toRows₁ L₁ 3 3] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [-Matrix.toRows₁_apply, hX₁0, hX₁1]
        rw [hM, det_fin_four, show B₂₂.det = Matrix.toRows₁ L₁ 2 2 * Matrix.toRows₁ L₁ 3 3 -
          Matrix.toRows₁ L₁ 2 3 * Matrix.toRows₁ L₁ 3 2 from by simp [B₂₂, Matrix.det_fin_two]]
        simp
      rw [← hd, hX₁_eq, Matrix.det_mul, hdet0, zero_mul]
    have hex_ab : ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧
        a * B₂₂ 0 0 + b * B₂₂ 1 0 = 0 ∧ a * B₂₂ 0 1 + b * B₂₂ 1 1 = 0 := by
      by_cases h00 : B₂₂ 0 0 = 0 ∧ B₂₂ 0 1 = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h00.1], by simp [h00.2]⟩
      · rw [not_and_or] at h00
        rcases h00 with h0 | h1
        · refine ⟨-B₂₂ 1 0, B₂₂ 0 0, Or.inr h0, by ring, ?_⟩
          rw [Matrix.det_fin_two] at hB₂₂_det; linear_combination hB₂₂_det
        · refine ⟨-B₂₂ 1 1, B₂₂ 0 1, Or.inr h1, ?_, by ring⟩
          rw [Matrix.det_fin_two] at hB₂₂_det; linear_combination -hB₂₂_det
    obtain ⟨a, b, hab, hkill0, hkill1⟩ := hex_ab
    obtain ⟨Q, hQdet, hQ10, hQ11⟩ := exists_sl2_second_row hab
    obtain ⟨hBQ, hBQstab⟩ := gCongr_block_mem_stab_df1 1 Q (by simp [hQdet])
    set gQ := gCongr (block4 1 0 0 Q) hBQ
    set L₂ := gQ.val * L₁
    have hnd₂ : IsNondegenPoint dfFirstHeavenly L₂ := by
      have hnd_L₁ : IsNondegenPoint dfFirstHeavenly L₁ := by
        rcases hnd with ⟨hL, hFL, g, hg, hdet⟩
        refine ⟨hL₁_lag, by rw [show L₁ = L * A from rfl, isPluckerForm_dfFirstHeavenly.mul_right,
          hFL, mul_zero], g, ?_, hdet⟩
        have : Matrix.toRows₂ (g.val * (L * A)) = Matrix.toRows₂ (g.val * L) * A := by
          rw [← Matrix.mul_assoc]; ext i j; simp [Matrix.toRows₂, Matrix.mul_apply]
        rw [this, hg, Matrix.zero_mul]
      rcases hBQstab with ⟨c, hc, hrel⟩
      exact (isNondegenPoint_spPullback gQ).mp ((isNondegenPoint_scale hc hrel).mpr hnd_L₁)
    have hX₂_eq : Matrix.toRows₁ L₂ = block4 1 0 0 Q * Matrix.toRows₁ L₁ := by
      have hmul : L₂ = Matrix.fromRows (block4 1 0 0 Q * Matrix.toRows₁ L₁)
          ((block4 1 0 0 Q)⁻¹.transpose * Matrix.toRows₂ L₁) := by
        change Matrix.fromBlocks (block4 1 0 0 Q) 0 0 _ * L₁ = _
        conv_lhs => rw [← fromRows_toRows L₁]
        rw [fromBlocks_mul_fromRows]; simp
      rw [hmul, Matrix.toRows₁_fromRows]
    have hX₂0 : ∀ j : Fin 4, Matrix.toRows₁ L₂ 0 j = if j = 0 then 1 else 0 := fun j ↦ by
      rw [hX₂_eq]
      simp only [block4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.one_apply,
        Matrix.zero_apply, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
        Nat.reduceLT, ↓reduceDIte, Fin.zero_eta, Fin.mk_one, ite_true, ite_false,
        Fin.reduceEq, one_mul, zero_mul, add_zero]
      exact hX₁0 j
    have hX₂1 : ∀ j : Fin 4, Matrix.toRows₁ L₂ 1 j = if j = 1 then 1 else 0 := fun j ↦ by
      rw [hX₂_eq]
      simp only [block4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.one_apply,
        Matrix.zero_apply, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
        Nat.reduceLT, ↓reduceDIte, Fin.zero_eta, Fin.mk_one, ite_true, ite_false,
        Fin.reduceEq, one_mul, zero_mul, add_zero, zero_add]
      exact hX₁1 j
    have hX₂32 : Matrix.toRows₁ L₂ 3 2 = 0 := by
      rw [hX₂_eq]
      simpa [block4, Matrix.mul_apply, Fin.sum_univ_four, hQ10, hQ11, B₂₂] using hkill0
    have hX₂33 : Matrix.toRows₁ L₂ 3 3 = 0 := by
      rw [hX₂_eq]
      simpa [block4, Matrix.mul_apply, Fin.sum_univ_four, hQ10, hQ11, B₂₂] using hkill1
    by_cases h2z : Matrix.toRows₁ L₂ 2 2 = 0 ∧ Matrix.toRows₁ L₂ 2 3 = 0
    · obtain ⟨U, C, hU, hC, hchart, hU22, hU23, hU33⟩ :=
        chart_S23_of_reduced_rank2 hnd₂.1 hX₂0 hX₂1 h2z.1 h2z.2 hX₂32 hX₂33
      have ⟨hF0, hdetG⟩ := symbolMat_det_ne_zero_in_chart isPluckerForm_dfFirstHeavenly hnd₂ hU hC hchart
      have hf23 : ∀ V : Mat4 K, V.IsSymm →
          spPullback (gPartialLeg ({2, 3} : Finset (Fin 4)))⁻¹ dfFirstHeavenly (graphFrame V) =
            V 0 2 * V 1 3 - V 0 3 * V 1 2 - V 2 2 * V 3 3 + V 2 3 ^ 2 := by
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
        simp only [spPullback, hinv, dfFirstHeavenly, frameMinor, det_fin_four, rowIdx]
        simp; ring
      have hfU : U 0 2 * U 1 3 - U 0 3 * U 1 2 = 0 := by
        rw [hf23 U hU, hU22, hU23, hU33] at hF0; linear_combination hF0
      have hGeq : symbolMat (affineEval (spPullback (gPartialLeg ({2, 3} : Finset (Fin 4)))⁻¹ dfFirstHeavenly)) U =
          !![0, 0, U 1 3 / 2, -U 1 2 / 2;
             0, 0, -U 0 3 / 2, U 0 2 / 2;
             U 1 3 / 2, -U 0 3 / 2, 0, 0;
             -U 1 2 / 2, U 0 2 / 2, 0, 0] := by
        apply symbolMat_eq_of_deriv1 (by ext i j; fin_cases i <;> fin_cases j <;> simp)
        intro H hH
        have hh02 : H 2 0 = H 0 2 := congrFun (congrFun hH 0) 2
        have hh03 : H 3 0 = H 0 3 := congrFun (congrFun hH 0) 3
        have hh12 : H 2 1 = H 1 2 := congrFun (congrFun hH 1) 2
        have hh13 : H 3 1 = H 1 3 := congrFun (congrFun hH 1) 3
        have hp : ∀ t : K, affineEval (spPullback (gPartialLeg ({2, 3} : Finset (Fin 4)))⁻¹ dfFirstHeavenly) (U + t • H) =
            (U 0 2 * U 1 3 - U 0 3 * U 1 2)
            + (U 0 2 * H 1 3 + H 0 2 * U 1 3 - U 0 3 * H 1 2 - H 0 3 * U 1 2) * t
            + (H 0 2 * H 1 3 - H 0 3 * H 1 2 - H 2 2 * H 3 3 + H 2 3 ^ 2) * t ^ 2
            + 0 * t ^ 3 + 0 * t ^ 4 := fun t ↦ by
          rw [affineEval, hf23 (U + t • H) (hU.add (hH.smul t))]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hU22, hU23, hU33]; ring
        rw [deriv1_eq_of_poly4 hp]
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
          hh02, hh03, hh12, hh13]; ring
      rw [hGeq, det_fin_four] at hdetG
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hdetG
      exact hdetG (by linear_combination (1 / 16 : K) * (U 0 2 * U 1 3 - U 0 3 * U 1 2) * hfU)
    · rw [not_and_or] at h2z
      obtain ⟨R, hRdet, hR0, hR1⟩ := exists_sl2_first_row h2z
      have hRu : IsUnit R.det := isUnit_iff_ne_zero.mpr (by rw [hRdet]; exact one_ne_zero)
      have hRinv_det : R⁻¹.det = 1 := by
        have h1 : R.det * R⁻¹.det = 1 := by
          rw [← Matrix.det_mul, Matrix.mul_nonsing_inv R hRu, Matrix.det_one]
        rw [hRdet, one_mul] at h1; exact h1
      set C₂ : Mat4 K := block4 1 0 0 R⁻¹
      have hC₂_det : IsUnit C₂.det := by
        have : C₂.det = R⁻¹.det := by simpa [C₂, Matrix.det_one, one_mul] using block4_det_upper 1 0 R⁻¹
        exact isUnit_iff_ne_zero.mpr (by rw [this, hRinv_det]; exact one_ne_zero)
      set L₃ := L₂ * C₂
      have hnd₃ : IsNondegenPoint dfFirstHeavenly L₃ := by
        rcases hnd₂ with ⟨hL, hFL, g, hg, hdet⟩
        refine ⟨isLagrangian_mul_right hL hC₂_det,
          by rw [show L₃ = L₂ * C₂ from rfl, isPluckerForm_dfFirstHeavenly.mul_right, hFL, mul_zero],
          g, ?_, hdet⟩
        have : Matrix.toRows₂ (g.val * (L₂ * C₂)) = Matrix.toRows₂ (g.val * L₂) * C₂ := by
          rw [← Matrix.mul_assoc]; ext i j; simp [Matrix.toRows₂, Matrix.mul_apply]
        rw [this, hg, Matrix.zero_mul]
      have hX₃_eq : Matrix.toRows₁ L₃ = Matrix.toRows₁ L₂ * C₂ := by
        ext i j; simp [L₃, Matrix.toRows₁, Matrix.mul_apply]
      have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hRu
      have hX₃0 : ∀ j : Fin 4, Matrix.toRows₁ L₃ 0 j = if j = 0 then 1 else 0 := fun j ↦ by
        rw [hX₃_eq]; fin_cases j <;> simp [-Matrix.toRows₁_apply, C₂, block4, Matrix.mul_apply, Fin.sum_univ_four, hX₂0]
      have hX₃1 : ∀ j : Fin 4, Matrix.toRows₁ L₃ 1 j = if j = 1 then 1 else 0 := fun j ↦ by
        rw [hX₃_eq]; fin_cases j <;> simp [-Matrix.toRows₁_apply, C₂, block4, Matrix.mul_apply, Fin.sum_univ_four, hX₂1]
      have hX₃22 : Matrix.toRows₁ L₃ 2 2 = 1 := by
        rw [hX₃_eq]
        have h00 := congrFun (congrFun hRRinv 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hR0, hR1, Matrix.one_apply_eq] at h00
        simpa [C₂, block4, Matrix.mul_apply, Fin.sum_univ_four] using h00
      have hX₃23 : Matrix.toRows₁ L₃ 2 3 = 0 := by
        rw [hX₃_eq]
        have h01 := congrFun (congrFun hRRinv 0) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hR0, hR1,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
        simpa [C₂, block4, Matrix.mul_apply, Fin.sum_univ_four] using h01
      have hX₃32 : Matrix.toRows₁ L₃ 3 2 = 0 := by
        rw [hX₃_eq]
        simp only [C₂, block4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.one_apply,
          Matrix.zero_apply, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
          Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Fin.zero_eta, Fin.mk_one, hX₂32, hX₂33,
          zero_mul, mul_zero, add_zero]
      have hX₃33 : Matrix.toRows₁ L₃ 3 3 = 0 := by
        rw [hX₃_eq]
        simp only [C₂, block4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.one_apply,
          Matrix.zero_apply, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
          Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Fin.zero_eta, Fin.mk_one, hX₂32, hX₂33,
          zero_mul, mul_zero, add_zero]
      obtain ⟨U, C, hU, hC, hchart, hU33⟩ :=
        chart_S3_of_reduced_rank3 hnd₃.1 hX₃0 hX₃1 hX₃22 hX₃23 hX₃32 hX₃33
      have ⟨hF0, hdetG⟩ := symbolMat_det_ne_zero_in_chart isPluckerForm_dfFirstHeavenly hnd₃ hU hC hchart
      have hf3 : ∀ V : Mat4 K, V.IsSymm →
          spPullback (gPartialLeg ({3} : Finset (Fin 4)))⁻¹ dfFirstHeavenly (graphFrame V) =
            V 0 2 * V 1 3 - V 0 3 * V 1 2 + V 3 3 := by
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
        simp only [spPullback, hinv, dfFirstHeavenly, frameMinor, det_fin_four, rowIdx]
        simp
      have hfU : U 0 2 * U 1 3 - U 0 3 * U 1 2 = 0 := by
        rw [hf3 U hU, hU33] at hF0; linear_combination hF0
      have hGeq : symbolMat (affineEval (spPullback (gPartialLeg ({3} : Finset (Fin 4)))⁻¹ dfFirstHeavenly)) U =
          !![0, 0, U 1 3 / 2, -U 1 2 / 2;
             0, 0, -U 0 3 / 2, U 0 2 / 2;
             U 1 3 / 2, -U 0 3 / 2, 0, 0;
             -U 1 2 / 2, U 0 2 / 2, 0, 1] := by
        apply symbolMat_eq_of_deriv1 (by ext i j; fin_cases i <;> fin_cases j <;> simp)
        intro H hH
        have hh02 : H 2 0 = H 0 2 := congrFun (congrFun hH 0) 2
        have hh03 : H 3 0 = H 0 3 := congrFun (congrFun hH 0) 3
        have hh12 : H 2 1 = H 1 2 := congrFun (congrFun hH 1) 2
        have hh13 : H 3 1 = H 1 3 := congrFun (congrFun hH 1) 3
        have hp : ∀ t : K, affineEval (spPullback (gPartialLeg ({3} : Finset (Fin 4)))⁻¹ dfFirstHeavenly) (U + t • H) =
            (U 0 2 * U 1 3 - U 0 3 * U 1 2)
            + (U 0 2 * H 1 3 + H 0 2 * U 1 3 - U 0 3 * H 1 2 - H 0 3 * U 1 2 + H 3 3) * t
            + (H 0 2 * H 1 3 - H 0 3 * H 1 2) * t ^ 2
            + 0 * t ^ 3 + 0 * t ^ 4 := fun t ↦ by
          rw [affineEval, hf3 (U + t • H) (hU.add (hH.smul t))]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hU33]; ring
        rw [deriv1_eq_of_poly4 hp]
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
          hh02, hh03, hh12, hh13]; ring
      rw [hGeq, det_fin_four] at hdetG
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hdetG
      exact hdetG (by linear_combination (1 / 16 : K) * (U 0 2 * U 1 3 - U 0 3 * U 1 2) * hfU)

/-- Reference point `P₁ = block4 0 1 1 0` for the first heavenly equation. -/
def df1RefMat : Mat4 K := block4 0 1 1 0

/-- **Transitivity for First Heavenly (4):** `Stab_{Sp(8, K)}(dfFirstHeavenly)` acts transitively on `X^{nd}`. -/
theorem dfFirstHeavenly_transitive : IsSpTransitive (dfFirstHeavenly (K := K)) := by
  apply isSpTransitive_of_basepoint (graphFrame df1RefMat)
  intro L hnd
  have hX : IsUnit (Matrix.toRows₁ L).det :=
    isUnit_iff_ne_zero.mpr (dfFirstHeavenly_det_toRows1_ne_zero hnd)
  obtain ⟨hU, hL⟩ := lagrangian_eq_graphFrame_mul hnd.1 hX
  set U := Matrix.toRows₂ L * (Matrix.toRows₁ L)⁻¹
  have hF_U : dfFirstHeavenly (graphFrame U) = 0 := by
    have h1 := hnd.2.1
    rw [hL, isPluckerForm_dfFirstHeavenly.mul_right] at h1
    exact (mul_eq_zero.mp h1).resolve_left hX.ne_zero
  set B : Mat2 K := !![U 0 2, U 0 3; U 1 2, U 1 3]
  have hBdet : B.det = 1 := by
    have h01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
    have h02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
    have h03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
    have h12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    have h13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
    simp only [dfFirstHeavenly, frameMinor, det_fin_four, graphFrame, rowIdx] at hF_U
    simp only [B, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    simp at hF_U; linear_combination hF_U
  let T₁ : Mat2 K := !![-U 0 0, -U 0 1; -U 0 1, -U 1 1]
  let T₂ : Mat2 K := !![-U 2 2, -U 2 3; -U 2 3, -U 3 3]
  have hT₁ : T₁.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [T₁]
  have hT₂ : T₂.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [T₂]
  obtain ⟨hT, hTstab⟩ := gTranslate_block_mem_stab_df1 T₁ T₂ hT₁ hT₂
  obtain ⟨hBA, hBAstab⟩ := gCongr_block_mem_stab_df1 B.transpose 1 (by simp [Matrix.det_transpose, hBdet])
  set g₁ := gTranslate (block4 T₁ 0 0 T₂) hT
  set g₂ := gCongr (block4 B.transpose 0 0 1) hBA
  have hU1 : U + block4 T₁ 0 0 T₂ = block4 0 B B.transpose 0 := by
    have h01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
    have h02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
    have h03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
    have h12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    have h13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
    have h23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [block4, T₁, T₂, B, h01, h02, h03, h12, h13, h23]
  have hU2 : (block4 B.transpose 0 0 1)⁻¹.transpose * block4 0 B B.transpose 0 *
      (block4 B.transpose 0 0 1)⁻¹ = df1RefMat := by
    have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr (by rw [hBdet]; exact one_ne_zero)
    have hBTu : IsUnit B.transpose.det := by rwa [Matrix.det_transpose]
    have hinv : (block4 B.transpose 0 0 1)⁻¹ = block4 B.transpose⁻¹ 0 0 1 := by
      apply Matrix.inv_eq_right_inv
      rw [block4_mul_diag, Matrix.mul_nonsing_inv B.transpose hBTu, Matrix.mul_one, block4_one]
    have hBinvT : B.transpose⁻¹.transpose = B⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
    have h1 := Matrix.nonsing_inv_mul B hBu
    have h2 : B.transpose * B.transpose⁻¹ = 1 := Matrix.mul_nonsing_inv B.transpose hBTu
    rw [hinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [df1RefMat, block4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl, Nat.reduceLT, ↓reduceDIte, Nat.reduceSub,
        Fin.zero_eta, Fin.mk_one, zero_mul, mul_zero, add_zero, zero_add, ite_true, ite_false,
        Fin.reduceEq]
    · exact by simpa [Matrix.mul_apply, Fin.sum_univ_two, ← hBinvT] using congrFun (congrFun h1 0) 0
    · exact by simpa [Matrix.mul_apply, Fin.sum_univ_two, ← hBinvT] using congrFun (congrFun h1 0) 1
    · exact by simpa [Matrix.mul_apply, Fin.sum_univ_two, ← hBinvT] using congrFun (congrFun h1 1) 0
    · exact by simpa [Matrix.mul_apply, Fin.sum_univ_two, ← hBinvT] using congrFun (congrFun h1 1) 1
    · exact by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h2 0) 0
    · exact by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h2 0) 1
    · exact by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h2 1) 0
    · exact by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h2 1) 1
  refine ⟨g₂ * g₁, hBAstab.mul hTstab, block4 B.transpose 0 0 1 * Matrix.toRows₁ L,
    by rw [Matrix.det_mul]; exact hBA.mul hX, ?_⟩
  conv_lhs => rw [hL]
  calc (g₂ * g₁).val * (graphFrame U * Matrix.toRows₁ L)
      = g₂.val * ((g₁.val * graphFrame U) * Matrix.toRows₁ L) := by
          change (g₂.val * g₁.val) * (graphFrame U * Matrix.toRows₁ L) = _
          simp only [Matrix.mul_assoc]
    _ = (g₂.val * graphFrame (block4 0 B B.transpose 0)) * Matrix.toRows₁ L := by
          rw [gTranslate_mul_graphFrame, hU1, Matrix.mul_assoc]
    _ = graphFrame df1RefMat * (block4 B.transpose 0 0 1 * Matrix.toRows₁ L) := by
          rw [gCongr_mul_graphFrame, hU2, Matrix.mul_assoc]

end FirstHeavenly

/-! ## 4. Second heavenly equation (`dfSecondHeavenly`): global transitivity -/

section SecondHeavenly

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem dfSecondHeavenly_graphFrame {V : Mat4 K} (hV : V.IsSymm) :
    dfSecondHeavenly (graphFrame V) = V 0 2 + V 1 3 + V 0 0 * V 1 1 - V 0 1 ^ 2 := by
  have h01 : V 1 0 = V 0 1 := congrFun (congrFun hV 0) 1
  simp [dfSecondHeavenly, frameMinor, det_fin_four, graphFrame, rowIdx, h01]
  ring

/-- `gCongr (block4 P 0 0 P⁻¹ᵀ)` with `P ∈ SL₂(K)` preserves `dfSecondHeavenly` identically. -/
private theorem gCongr_sl2_mem_stab_df2 (P : Mat2 K) (hP : P.det = 1) :
    let A := block4 P 0 0 P⁻¹.transpose
    ∃ hA : IsUnit A.det, InSpStab dfSecondHeavenly (gCongr A hA) := by
  intro A
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr (by rw [hP]; exact one_ne_zero)
  have hPinv_det : P⁻¹.det = 1 := by
    have : P.det * P⁻¹.det = 1 := by rw [← Matrix.det_mul, Matrix.mul_nonsing_inv P hPu, Matrix.det_one]
    rw [hP, one_mul] at this; exact this
  have hAdet : A.det = 1 := by
    rw [block4_det_upper, Matrix.det_transpose, hP, hPinv_det, mul_one]
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (by rw [hAdet]; exact one_ne_zero)
  refine ⟨hA, 1, one_ne_zero, fun L hL ↦ ?_⟩
  rw [one_mul]
  have hpl : IsPluckerForm (spPullback (gCongr A hA) dfSecondHeavenly) :=
    isPluckerForm_dfSecondHeavenly.pullback _
  refine (IsPluckerForm.eq_on_lagrangian_of_eq_on_symm hpl isPluckerForm_dfSecondHeavenly
    fun U hU ↦ ?_) L hL
  rw [spPullback_gCongr_graphFrame isPluckerForm_dfSecondHeavenly A hA U, hAdet, one_mul]
  have hAinv : A⁻¹ = block4 P⁻¹ 0 0 P.transpose := by
    apply Matrix.inv_eq_right_inv
    have h2 : P⁻¹.transpose * P.transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv P hPu, Matrix.transpose_one]
    rw [block4_mul_diag, Matrix.mul_nonsing_inv P hPu, h2, block4_one]
  have hPinv_eq : P⁻¹ = !![P 1 1, -P 0 1; -P 1 0, P 0 0] := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.det_fin_two] at hP
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_two]; first | linear_combination hP | ring)
  have hUs : (A⁻¹.transpose * U * A⁻¹).IsSymm := by
    show (A⁻¹.transpose * U * A⁻¹).transpose = _
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hU.eq, Matrix.mul_assoc]
  rw [dfSecondHeavenly_graphFrame hUs, dfSecondHeavenly_graphFrame hU, hAinv, hPinv_eq]
  have h01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
  rw [Matrix.det_fin_two] at hP
  simp only [block4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Fin.zero_eta, Fin.mk_one,
    Matrix.zero_apply, zero_mul, mul_zero, add_zero, zero_add, h01]
  linear_combination ((U 0 2 + U 1 3) + (U 0 0 * U 1 1 - U 0 1 ^ 2) * (P 0 0 * P 1 1 - P 0 1 * P 1 0 + 1)) * hP

omit [CharZero K] in
/-- A `4 × 4` matrix whose bottom-right `3 × 3` submatrix has all `2 × 2` minors zero is singular. -/
private theorem det_zero_of_minor2_sub123_zero (G : Mat4 K)
    (h12_12 : G 1 1 * G 2 2 - G 1 2 * G 2 1 = 0)
    (h12_13 : G 1 1 * G 2 3 - G 1 3 * G 2 1 = 0)
    (h12_23 : G 1 2 * G 2 3 - G 1 3 * G 2 2 = 0)
    (h13_12 : G 1 1 * G 3 2 - G 1 2 * G 3 1 = 0)
    (h13_13 : G 1 1 * G 3 3 - G 1 3 * G 3 1 = 0)
    (h13_23 : G 1 2 * G 3 3 - G 1 3 * G 3 2 = 0)
    (h23_12 : G 2 1 * G 3 2 - G 2 2 * G 3 1 = 0)
    (h23_13 : G 2 1 * G 3 3 - G 2 3 * G 3 1 = 0)
    (h23_23 : G 2 2 * G 3 3 - G 2 3 * G 3 2 = 0) :
    G.det = 0 := by
  rw [det_fin_four]
  linear_combination
    (G 0 0 * G 1 1 - G 0 1 * G 1 0) * h23_23
    - (G 0 0 * G 1 2 - G 0 2 * G 1 0) * h23_13
    + (G 0 0 * G 1 3 - G 0 3 * G 1 0) * h23_12
    + G 0 1 * G 2 0 * h13_23
    - G 0 2 * G 2 0 * h13_13
    + G 0 3 * G 2 0 * h13_12
    - G 0 1 * G 3 0 * h12_23
    + G 0 2 * G 3 0 * h12_13
    - G 0 3 * G 3 0 * h12_12

/-- When `0 ∈ S` and row `0` of `U` is zero, `dfSecondHeavenly ((gPartialLeg S)⁻¹ * graphFrame U) = 0`
forces `det(symbolMat) = 0` uniformly across all 8 charts `0 ∈ S`. -/
private theorem df2_det_symbol_zero_of_row0_zero (S : Finset (Fin 4)) (h0S : (0 : Fin 4) ∈ S)
    {U : Mat4 K} (hU : U.IsSymm) (hU0 : ∀ j : Fin 4, U 0 j = 0)
    (hF0 : spPullback (gPartialLeg S)⁻¹ dfSecondHeavenly (graphFrame U) = 0) :
    (symbolMat (affineEval (spPullback (gPartialLeg S)⁻¹ dfSecondHeavenly)) U).det = 0 := by
  let s1 : K := if (1 : Fin 4) ∈ S then 1 else 0
  let s2 : K := if (2 : Fin 4) ∈ S then 1 else 0
  let s3 : K := if (3 : Fin 4) ∈ S then 1 else 0
  let a1 : K := s1; let b1 : K := 1 - s1
  let a2 : K := 1 - s2; let b2 : K := -s2
  let a3 : K := 1 - s3; let b3 : K := -s3
  let d3 : Mat4 K → K := fun V ↦
    (!![a1 + b1 * V 1 1, b1 * V 1 2, b1 * V 1 3;
        b2 * V 1 2, a2 + b2 * V 2 2, b2 * V 2 3;
        b3 * V 1 3, b3 * V 2 3, a3 + b3 * V 3 3] : Mat3 K).det
  have hval_zero_row0 : ∀ V : Mat4 K, V.IsSymm → (∀ j : Fin 4, V 0 j = 0) →
      spPullback (gPartialLeg S)⁻¹ dfSecondHeavenly (graphFrame V) = d3 V := by
    intro V hV hV0
    have hV0c : ∀ i : Fin 4, V i 0 = 0 := fun i ↦ by
      have : V i 0 = V 0 i := congrFun (congrFun hV 0) i
      rw [this, hV0 i]
    have hV12 : V 2 1 = V 1 2 := congrFun (congrFun hV 1) 2
    have hV13 : V 3 1 = V 1 3 := congrFun (congrFun hV 1) 3
    have hV23 : V 3 2 = V 2 3 := congrFun (congrFun hV 2) 3
    have hmul : (gPartialLeg S)⁻¹.val * graphFrame V = Matrix.fromRows
        !![0, 0, 0, 0;
           0, 1 - s1 - s1 * V 1 1, -s1 * V 1 2, -s1 * V 1 3;
           0, b2 * V 1 2, a2 + b2 * V 2 2, b2 * V 2 3;
           0, b3 * V 1 3, b3 * V 2 3, a3 + b3 * V 3 3]
        !![1, 0, 0, 0;
           0, a1 + b1 * V 1 1, b1 * V 1 2, b1 * V 1 3;
           0, (1 - s2) * V 1 2, s2 + (1 - s2) * V 2 2, (1 - s2) * V 2 3;
           0, (1 - s3) * V 1 3, (1 - s3) * V 2 3, s3 + (1 - s3) * V 3 3] := by
      rw [gPartialLeg_inv_val, graphFrame, fromBlocks_mul_fromRows]
      congr 1
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.diagonal_mul, h0S, hV0, hV0c, hV12, hV13, hV23, s1, s2, s3,
            a2, a3, b2, b3] <;> split_ifs <;> ring
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.diagonal_mul, h0S, hV0, hV0c, hV12, hV13, hV23, s1, s2, s3,
            a1, b1] <;> split_ifs <;> ring
    simp only [spPullback, hmul, dfSecondHeavenly, frameMinor, rowIdx, det_fin_four, d3,
      Matrix.det_fin_three]
    simp; ring
  have hd3U : d3 U = 0 := by rw [← hval_zero_row0 U hU hU0]; exact hF0
  set G := symbolMat (affineEval (spPullback (gPartialLeg S)⁻¹ dfSecondHeavenly)) U
  have hG_sub : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      G i j = deriv1 d3 U (symBasis i j) := by
    intro i j hi hj
    have hsym0 : ∀ k : Fin 4, symBasis (K := K) i j 0 k = 0 := fun k ↦ by
      simp [symBasis, Matrix.single, hi, hj]
    have hsym := symBasis_isSymm (K := K) i j
    have hev : ∀ t : K, affineEval (spPullback (gPartialLeg S)⁻¹ dfSecondHeavenly)
        (U + t • symBasis i j) = d3 (U + t • symBasis i j) := fun t ↦
      hval_zero_row0 (U + t • symBasis i j) (hU.add (hsym.smul t))
        (fun k ↦ by simp [hU0 k, hsym0 k])
    have hev_sub : ∀ t : K, affineEval (spPullback (gPartialLeg S)⁻¹ dfSecondHeavenly)
        (U - t • symBasis i j) = d3 (U - t • symBasis i j) := fun t ↦ by
      rw [sub_eq_add_neg, ← neg_smul]; exact hev (-t)
    have h1 := hev 1; rw [one_smul] at h1
    have hm1 := hev_sub 1; rw [one_smul] at hm1
    have h2 := hev 2; have hm2 := hev_sub 2
    change deriv1 (affineEval (spPullback (gPartialLeg S)⁻¹ dfSecondHeavenly)) U (symBasis i j) =
      deriv1 d3 U (symBasis i j)
    simp only [deriv1, h1, hm1, h2, hm2]
  have hd3_deriv : ∀ H : Mat4 K, H.IsSymm →
      deriv1 d3 U H =
        b1 * ((a2 + b2 * U 2 2) * (a3 + b3 * U 3 3) - b2 * b3 * U 2 3 ^ 2) * H 1 1
      + 2 * (b1 * b2 * (b3 * U 1 3 * U 2 3 - (a3 + b3 * U 3 3) * U 1 2)) * H 1 2
      + 2 * (b1 * b3 * (b2 * U 1 2 * U 2 3 - (a2 + b2 * U 2 2) * U 1 3)) * H 1 3
      + b2 * ((a1 + b1 * U 1 1) * (a3 + b3 * U 3 3) - b1 * b3 * U 1 3 ^ 2) * H 2 2
      + 2 * (b2 * b3 * (b1 * U 1 2 * U 1 3 - (a1 + b1 * U 1 1) * U 2 3)) * H 2 3
      + b3 * ((a1 + b1 * U 1 1) * (a2 + b2 * U 2 2) - b1 * b2 * U 1 2 ^ 2) * H 3 3 := by
    intro H _
    have hp : ∀ t : K, d3 (U + t • H) =
        d3 U
        + (b1 * ((a2 + b2 * U 2 2) * (a3 + b3 * U 3 3) - b2 * b3 * U 2 3 ^ 2) * H 1 1
          + 2 * (b1 * b2 * (b3 * U 1 3 * U 2 3 - (a3 + b3 * U 3 3) * U 1 2)) * H 1 2
          + 2 * (b1 * b3 * (b2 * U 1 2 * U 2 3 - (a2 + b2 * U 2 2) * U 1 3)) * H 1 3
          + b2 * ((a1 + b1 * U 1 1) * (a3 + b3 * U 3 3) - b1 * b3 * U 1 3 ^ 2) * H 2 2
          + 2 * (b2 * b3 * (b1 * U 1 2 * U 1 3 - (a1 + b1 * U 1 1) * U 2 3)) * H 2 3
          + b3 * ((a1 + b1 * U 1 1) * (a2 + b2 * U 2 2) - b1 * b2 * U 1 2 ^ 2) * H 3 3) * t
        + (a1 * b2 * b3 * (H 2 2 * H 3 3 - H 2 3 ^ 2)
          + a2 * b1 * b3 * (H 1 1 * H 3 3 - H 1 3 ^ 2)
          + a3 * b1 * b2 * (H 1 1 * H 2 2 - H 1 2 ^ 2)
          + b1 * b2 * b3 * (H 1 1 * H 2 2 * U 3 3 - 2 * H 1 1 * H 2 3 * U 2 3 + H 1 1 * H 3 3 * U 2 2
            - H 1 2 ^ 2 * U 3 3 + 2 * H 1 2 * H 1 3 * U 2 3 + 2 * H 1 2 * H 2 3 * U 1 3
            - 2 * H 1 2 * H 3 3 * U 1 2 - H 1 3 ^ 2 * U 2 2 - 2 * H 1 3 * H 2 2 * U 1 3
            + 2 * H 1 3 * H 2 3 * U 1 2 + H 2 2 * H 3 3 * U 1 1 - H 2 3 ^ 2 * U 1 1)) * t ^ 2
        + (b1 * b2 * b3 * (H 1 1 * H 2 2 * H 3 3 - H 1 1 * H 2 3 ^ 2 - H 1 2 ^ 2 * H 3 3
            + 2 * H 1 2 * H 1 3 * H 2 3 - H 1 3 ^ 2 * H 2 2)) * t ^ 3
        + 0 * t ^ 4 := fun t ↦ by
      simp only [d3, Matrix.det_fin_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
      ring
    exact deriv1_eq_of_poly4 hp
  have g11 : G 1 1 = b1 * ((a2 + b2 * U 2 2) * (a3 + b3 * U 3 3) - b2 * b3 * U 2 3 ^ 2) := by
    rw [hG_sub 1 1 (by decide) (by decide), hd3_deriv _ (symBasis_isSymm 1 1)]
    simp [symBasis, Matrix.single]; ring
  have g12 : G 1 2 = b1 * b2 * (b3 * U 1 3 * U 2 3 - (a3 + b3 * U 3 3) * U 1 2) := by
    rw [hG_sub 1 2 (by decide) (by decide), hd3_deriv _ (symBasis_isSymm 1 2)]
    simp [symBasis, Matrix.single]; ring
  have g21 : G 2 1 = G 1 2 := by
    rw [hG_sub 2 1 (by decide) (by decide), hG_sub 1 2 (by decide) (by decide)]
    congr 1; ext a b; simp [symBasis, add_comm]
  have g13 : G 1 3 = b1 * b3 * (b2 * U 1 2 * U 2 3 - (a2 + b2 * U 2 2) * U 1 3) := by
    rw [hG_sub 1 3 (by decide) (by decide), hd3_deriv _ (symBasis_isSymm 1 3)]
    simp [symBasis, Matrix.single]; ring
  have g31 : G 3 1 = G 1 3 := by
    rw [hG_sub 3 1 (by decide) (by decide), hG_sub 1 3 (by decide) (by decide)]
    congr 1; ext a b; simp [symBasis, add_comm]
  have g22 : G 2 2 = b2 * ((a1 + b1 * U 1 1) * (a3 + b3 * U 3 3) - b1 * b3 * U 1 3 ^ 2) := by
    rw [hG_sub 2 2 (by decide) (by decide), hd3_deriv _ (symBasis_isSymm 2 2)]
    simp [symBasis, Matrix.single]; ring
  have g23 : G 2 3 = b2 * b3 * (b1 * U 1 2 * U 1 3 - (a1 + b1 * U 1 1) * U 2 3) := by
    rw [hG_sub 2 3 (by decide) (by decide), hd3_deriv _ (symBasis_isSymm 2 3)]
    simp [symBasis, Matrix.single]; ring
  have g32 : G 3 2 = G 2 3 := by
    rw [hG_sub 3 2 (by decide) (by decide), hG_sub 2 3 (by decide) (by decide)]
    congr 1; ext a b; simp [symBasis, add_comm]
  have g33 : G 3 3 = b3 * ((a1 + b1 * U 1 1) * (a2 + b2 * U 2 2) - b1 * b2 * U 1 2 ^ 2) := by
    rw [hG_sub 3 3 (by decide) (by decide), hd3_deriv _ (symBasis_isSymm 3 3)]
    simp [symBasis, Matrix.single]; ring
  have hd3U_exp :
      (a1 + b1 * U 1 1) * ((a2 + b2 * U 2 2) * (a3 + b3 * U 3 3) - b2 * b3 * U 2 3 ^ 2)
      - b1 * b2 * U 1 2 * (U 1 2 * (a3 + b3 * U 3 3) - b3 * U 1 3 * U 2 3)
      + b1 * b3 * U 1 3 * (b2 * U 1 2 * U 2 3 - (a2 + b2 * U 2 2) * U 1 3) = 0 := by
    simp only [d3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hd3U
    linear_combination hd3U
  apply det_zero_of_minor2_sub123_zero G
  · rw [g21, g11, g22, g12]; linear_combination b1 * b2 * (a3 + b3 * U 3 3) * hd3U_exp
  · rw [g21, g11, g23, g13, g12]; linear_combination -b1 * b2 * b3 * U 2 3 * hd3U_exp
  · rw [g12, g23, g13, g22]; linear_combination b1 * b2 * b3 * U 1 3 * hd3U_exp
  · rw [g32, g31, g11, g23, g12, g13]; linear_combination -b1 * b2 * b3 * U 2 3 * hd3U_exp
  · rw [g31, g11, g33, g13]; linear_combination b1 * b3 * (a2 + b2 * U 2 2) * hd3U_exp
  · rw [g32, g12, g33, g13, g23]; linear_combination -b1 * b2 * b3 * U 1 2 * hd3U_exp
  · rw [g21, g32, g31, g22, g12, g23, g13]; linear_combination b1 * b2 * b3 * U 1 3 * hd3U_exp
  · rw [g21, g31, g33, g23, g12, g13]; linear_combination -b1 * b2 * b3 * U 1 2 * hd3U_exp
  · rw [g32, g22, g33, g23]; linear_combination b2 * b3 * (a1 + b1 * U 1 1) * hd3U_exp

/-- Chart `S = {2, 3}` with `u₂₂ = u₂₃ = u₃₃ = 0` has vanishing symbol determinant for `dfSecondHeavenly`. -/
private theorem df2_S23_det_zero {U : Mat4 K} (hU : U.IsSymm)
    (hU22 : U 2 2 = 0) (hU23 : U 2 3 = 0) (hU33 : U 3 3 = 0)
    (hF0 : spPullback (gPartialLeg ({2, 3} : Finset (Fin 4)))⁻¹ dfSecondHeavenly (graphFrame U) = 0) :
    (symbolMat (affineEval (spPullback (gPartialLeg ({2, 3} : Finset (Fin 4)))⁻¹ dfSecondHeavenly)) U).det = 0 := by
  have hinv23 : ∀ V : Mat4 K, V.IsSymm →
      (gPartialLeg ({2, 3} : Finset (Fin 4)))⁻¹.val * graphFrame V =
        Matrix.fromRows
          !![1, 0, 0, 0; 0, 1, 0, 0; -V 0 2, -V 1 2, -V 2 2, -V 2 3; -V 0 3, -V 1 3, -V 2 3, -V 3 3]
          !![V 0 0, V 0 1, V 0 2, V 0 3; V 0 1, V 1 1, V 1 2, V 1 3; 0, 0, 1, 0; 0, 0, 0, 1] := by
    intro V hV
    have hV01 : V 1 0 = V 0 1 := congrFun (congrFun hV 0) 1
    have hV02 : V 2 0 = V 0 2 := congrFun (congrFun hV 0) 2
    have hV03 : V 3 0 = V 0 3 := congrFun (congrFun hV 0) 3
    have hV12 : V 2 1 = V 1 2 := congrFun (congrFun hV 1) 2
    have hV13 : V 3 1 = V 1 3 := congrFun (congrFun hV 1) 3
    have hV23 : V 3 2 = V 2 3 := congrFun (congrFun hV 2) 3
    rw [gPartialLeg_inv_val, graphFrame, fromBlocks_mul_fromRows]
    congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_mul, hV01, hV02, hV03, hV12, hV13, hV23])
  have hf23_at_U : spPullback (gPartialLeg ({2, 3} : Finset (Fin 4)))⁻¹ dfSecondHeavenly (graphFrame U) =
      (U 0 2 * U 1 3 - U 0 3 * U 1 2) ^ 2 := by
    simp only [spPullback, hinv23 U hU, dfSecondHeavenly, frameMinor, det_fin_four, rowIdx,
      hU22, hU23, hU33]
    simp; ring
  have hdet01 : U 0 2 * U 1 3 - U 0 3 * U 1 2 = 0 := by
    rw [hf23_at_U] at hF0; exact sq_eq_zero_iff.mp hF0
  apply Matrix.det_eq_zero_of_row_eq_zero 0
  intro j
  change deriv1 (affineEval (spPullback (gPartialLeg ({2, 3} : Finset (Fin 4)))⁻¹ dfSecondHeavenly))
    U (symBasis 0 j) = 0
  have hsym := symBasis_isSymm (K := K) 0 j
  have h00_22 : ∀ t : K, (U + t • symBasis (K := K) 0 j) 2 2 = 0 := fun t ↦ by
    fin_cases j <;> simp [symBasis, Matrix.single, hU22]
  have h00_23 : ∀ t : K, (U + t • symBasis (K := K) 0 j) 2 3 = 0 := fun t ↦ by
    fin_cases j <;> simp [symBasis, Matrix.single, hU23]
  have h00_33 : ∀ t : K, (U + t • symBasis (K := K) 0 j) 3 3 = 0 := fun t ↦ by
    fin_cases j <;> simp [symBasis, Matrix.single, hU33]
  have hev : ∀ t : K, affineEval (spPullback (gPartialLeg ({2, 3} : Finset (Fin 4)))⁻¹ dfSecondHeavenly)
      (U + t • symBasis (K := K) 0 j) =
      ((U + t • symBasis (K := K) 0 j) 0 2 * (U + t • symBasis (K := K) 0 j) 1 3 -
        (U + t • symBasis (K := K) 0 j) 0 3 * (U + t • symBasis (K := K) 0 j) 1 2) ^ 2 := fun t ↦ by
    simp only [affineEval, spPullback, hinv23 (U + t • symBasis (K := K) 0 j) (hU.add (hsym.smul t)),
      dfSecondHeavenly, frameMinor, det_fin_four, rowIdx]
    simp [h00_22 t, h00_23 t, h00_33 t]; ring
  have hpoly : ∀ t : K, affineEval (spPullback (gPartialLeg ({2, 3} : Finset (Fin 4)))⁻¹ dfSecondHeavenly)
      (U + t • symBasis (K := K) 0 j) =
      0 + 0 * t + ((symBasis (K := K) 0 j 0 2 * U 1 3 - symBasis (K := K) 0 j 0 3 * U 1 2) ^ 2) * t ^ 2
        + 0 * t ^ 3 + 0 * t ^ 4 := fun t ↦ by
    rw [hev t]
    have h12 : symBasis (K := K) 0 j 1 2 = 0 := by fin_cases j <;> simp [symBasis, Matrix.single]
    have h13 : symBasis (K := K) 0 j 1 3 = 0 := by fin_cases j <;> simp [symBasis, Matrix.single]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h12, h13, mul_zero, add_zero]
    have hlin : (U 0 2 + t * symBasis (K := K) 0 j 0 2) * U 1 3 -
        (U 0 3 + t * symBasis (K := K) 0 j 0 3) * U 1 2 =
        t * (symBasis (K := K) 0 j 0 2 * U 1 3 - symBasis (K := K) 0 j 0 3 * U 1 2) := by
      linear_combination hdet01
    rw [hlin]; ring
  exact deriv1_eq_of_poly4 hpoly

/-- Chart `S = {3}` with `u₃₃ = 0` has vanishing symbol determinant for `dfSecondHeavenly`. -/
private theorem df2_S3_det_zero {U : Mat4 K} (hU : U.IsSymm) (hU33 : U 3 3 = 0) :
    (symbolMat (affineEval (spPullback (gPartialLeg ({3} : Finset (Fin 4)))⁻¹ dfSecondHeavenly)) U).det = 0 := by
  have hf3 : ∀ V : Mat4 K, V.IsSymm →
      spPullback (gPartialLeg ({3} : Finset (Fin 4)))⁻¹ dfSecondHeavenly (graphFrame V) =
        -V 0 0 * V 1 1 * V 3 3 + V 0 0 * V 1 3 ^ 2 + V 0 1 ^ 2 * V 3 3 - 2 * V 0 1 * V 0 3 * V 1 3
        - V 0 2 * V 3 3 + V 0 3 ^ 2 * V 1 1 + V 0 3 * V 2 3 + V 1 3 := by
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
    simp only [spPullback, hinv, dfSecondHeavenly, frameMinor, det_fin_four, rowIdx]
    simp; ring
  have hGeq : symbolMat (affineEval (spPullback (gPartialLeg ({3} : Finset (Fin 4)))⁻¹ dfSecondHeavenly)) U =
      !![U 1 3 ^ 2, -U 0 3 * U 1 3, 0, -U 0 1 * U 1 3 + U 0 3 * U 1 1 + U 2 3 / 2;
         -U 0 3 * U 1 3, U 0 3 ^ 2, 0, U 0 0 * U 1 3 - U 0 1 * U 0 3 + 1 / 2;
         0, 0, 0, U 0 3 / 2;
         -U 0 1 * U 1 3 + U 0 3 * U 1 1 + U 2 3 / 2, U 0 0 * U 1 3 - U 0 1 * U 0 3 + 1 / 2,
           U 0 3 / 2, -U 0 0 * U 1 1 + U 0 1 ^ 2 - U 0 2] := by
    apply symbolMat_eq_of_deriv1 (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    intro H hH
    have hh01 : H 1 0 = H 0 1 := congrFun (congrFun hH 0) 1
    have hh02 : H 2 0 = H 0 2 := congrFun (congrFun hH 0) 2
    have hh03 : H 3 0 = H 0 3 := congrFun (congrFun hH 0) 3
    have hh12 : H 2 1 = H 1 2 := congrFun (congrFun hH 1) 2
    have hh13 : H 3 1 = H 1 3 := congrFun (congrFun hH 1) 3
    have hh23 : H 3 2 = H 2 3 := congrFun (congrFun hH 2) 3
    have hp : ∀ t : K, affineEval (spPullback (gPartialLeg ({3} : Finset (Fin 4)))⁻¹ dfSecondHeavenly) (U + t • H) =
        (U 0 0 * U 1 3 ^ 2 - 2 * U 0 1 * U 0 3 * U 1 3 + U 0 3 ^ 2 * U 1 1 + U 0 3 * U 2 3 + U 1 3)
        + (U 1 3 ^ 2 * H 0 0 - 2 * U 0 3 * U 1 3 * H 0 1 + U 0 3 ^ 2 * H 1 1
          + (-2 * U 0 1 * U 1 3 + 2 * U 0 3 * U 1 1 + U 2 3) * H 0 3
          + (2 * U 0 0 * U 1 3 - 2 * U 0 1 * U 0 3 + 1) * H 1 3
          + U 0 3 * H 2 3 + (-U 0 0 * U 1 1 + U 0 1 ^ 2 - U 0 2) * H 3 3) * t
        + (-U 0 0 * H 1 1 * H 3 3 - H 0 0 * U 1 1 * H 3 3 + U 0 0 * H 1 3 ^ 2 + 2 * H 0 0 * U 1 3 * H 1 3
          + 2 * U 0 1 * H 0 1 * H 3 3 - 2 * U 0 1 * H 0 3 * H 1 3 - 2 * H 0 1 * U 0 3 * H 1 3
          - 2 * H 0 1 * H 0 3 * U 1 3 - H 0 2 * H 3 3 + U 1 1 * H 0 3 ^ 2 + 2 * U 0 3 * H 0 3 * H 1 1
          + H 0 3 * H 2 3) * t ^ 2
        + (-H 0 0 * H 1 1 * H 3 3 + H 0 0 * H 1 3 ^ 2 + H 0 1 ^ 2 * H 3 3 - 2 * H 0 1 * H 0 3 * H 1 3
          + H 0 3 ^ 2 * H 1 1) * t ^ 3
        + 0 * t ^ 4 := fun t ↦ by
      rw [affineEval, hf3 (U + t • H) (hU.add (hH.smul t))]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hU33]; ring
    rw [deriv1_eq_of_poly4 hp]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
      hh01, hh02, hh03, hh12, hh13, hh23]; ring
  rw [hGeq, det_fin_four]; simp; ring

/-- Every nondegenerate point of `dfSecondHeavenly` lies in the affine chart `det(toRows₁ L) ≠ 0`. -/
private theorem dfSecondHeavenly_det_toRows1_ne_zero {L : Frame4 K}
    (hnd : IsNondegenPoint dfSecondHeavenly L) : (Matrix.toRows₁ L).det ≠ 0 := by
  intro hX0
  have hnot_row0 : ∀ L' : Frame4 K, IsNondegenPoint dfSecondHeavenly L' →
      ¬(∀ j : Fin 4, Matrix.toRows₁ L' 0 j = 0) := by
    intro L' hnd' hrow0
    obtain ⟨S, U, A, hU, hA, hchart, _⟩ := exists_partialLeg_graphFrame hnd'.1
    obtain ⟨h0S, hU0⟩ := row0_zero_in_partialLeg_chart hrow0 hA hchart
    have ⟨hF0, hdetG⟩ := symbolMat_det_ne_zero_in_chart isPluckerForm_dfSecondHeavenly hnd' hU hA hchart
    exact hdetG (df2_det_symbol_zero_of_row0_zero S h0S hU hU0 hF0)
  rcases top2_dependent_or_col_reduce (Matrix.toRows₁ L) with
      ⟨a, b, hab, hrowdep⟩ | ⟨C, hCdet, hX0', hX1'⟩
  · obtain ⟨P, hPdet, hP0, hP1⟩ := exists_sl2_first_row hab
    obtain ⟨hA, hAstab⟩ := gCongr_sl2_mem_stab_df2 P hPdet
    let g := gCongr (block4 P 0 0 P⁻¹.transpose) hA
    have hnd' : IsNondegenPoint dfSecondHeavenly (g.val * L) :=
      isNondegenPoint_of_stab isPluckerForm_dfSecondHeavenly hAstab hnd
    have hrow0' : ∀ j : Fin 4, Matrix.toRows₁ (g.val * L) 0 j = 0 := fun j ↦ by
      have h1 : Matrix.toRows₁ (g.val * L) = block4 P 0 0 P⁻¹.transpose * Matrix.toRows₁ L := by
        change Matrix.toRows₁ (Matrix.fromBlocks (block4 P 0 0 P⁻¹.transpose) 0 0 _ * L) = _
        conv_lhs => rw [← fromRows_toRows L]
        rw [fromBlocks_mul_fromRows]; simp
      rw [h1]
      simp only [Matrix.mul_apply, Fin.sum_univ_four, block4, Matrix.of_apply, Fin.val_zero,
        Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, Nat.reduceLT, ↓reduceDIte,
        Fin.zero_eta, Fin.mk_one, Matrix.zero_apply, zero_mul, add_zero, hP0, hP1]
      exact hrowdep j
    exact hnot_row0 (g.val * L) hnd' hrow0'
  · set L₁ := L * C
    have hnd₁ : IsNondegenPoint dfSecondHeavenly L₁ := by
      rcases hnd with ⟨hL, hFL, g, hg, hdet⟩
      refine ⟨isLagrangian_mul_right hL hCdet,
        by rw [show L₁ = L * C from rfl, isPluckerForm_dfSecondHeavenly.mul_right, hFL, mul_zero],
        g, ?_, hdet⟩
      have : Matrix.toRows₂ (g.val * (L * C)) = Matrix.toRows₂ (g.val * L) * C := by
        rw [← Matrix.mul_assoc]; ext i j; simp [Matrix.toRows₂, Matrix.mul_apply]
      rw [this, hg, Matrix.zero_mul]
    have hX₁_eq : Matrix.toRows₁ L₁ = Matrix.toRows₁ L * C := by
      ext i j; simp [L₁, Matrix.toRows₁, Matrix.mul_apply]
    have hX₁0 : ∀ j : Fin 4, Matrix.toRows₁ L₁ 0 j = if j = 0 then 1 else 0 := by
      rw [hX₁_eq]; exact hX0'
    have hX₁1 : ∀ j : Fin 4, Matrix.toRows₁ L₁ 1 j = if j = 1 then 1 else 0 := by
      rw [hX₁_eq]; exact hX1'
    set X₂ : Mat2 K := !![Matrix.toRows₁ L₁ 2 2, Matrix.toRows₁ L₁ 2 3;
                          Matrix.toRows₁ L₁ 3 2, Matrix.toRows₁ L₁ 3 3]
    have hX₂_det : X₂.det = 0 := by
      have hd : (Matrix.toRows₁ L₁).det = X₂.det := by
        have hM : Matrix.toRows₁ L₁ = !![1, 0, 0, 0; 0, 1, 0, 0;
            Matrix.toRows₁ L₁ 2 0, Matrix.toRows₁ L₁ 2 1, Matrix.toRows₁ L₁ 2 2, Matrix.toRows₁ L₁ 2 3;
            Matrix.toRows₁ L₁ 3 0, Matrix.toRows₁ L₁ 3 1, Matrix.toRows₁ L₁ 3 2, Matrix.toRows₁ L₁ 3 3] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [-Matrix.toRows₁_apply, hX₁0, hX₁1]
        rw [hM, det_fin_four, show X₂.det = Matrix.toRows₁ L₁ 2 2 * Matrix.toRows₁ L₁ 3 3 -
          Matrix.toRows₁ L₁ 2 3 * Matrix.toRows₁ L₁ 3 2 from by simp [X₂, Matrix.det_fin_two]]
        simp
      rw [← hd, hX₁_eq, Matrix.det_mul, hX0, zero_mul]
    have hex_ab : ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧
        a * X₂ 0 0 + b * X₂ 1 0 = 0 ∧ a * X₂ 0 1 + b * X₂ 1 1 = 0 := by
      by_cases h00 : X₂ 0 0 = 0 ∧ X₂ 0 1 = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h00.1], by simp [h00.2]⟩
      · rw [not_and_or] at h00
        rcases h00 with h0 | h1
        · refine ⟨-X₂ 1 0, X₂ 0 0, Or.inr h0, by ring, ?_⟩
          rw [Matrix.det_fin_two] at hX₂_det; linear_combination hX₂_det
        · refine ⟨-X₂ 1 1, X₂ 0 1, Or.inr h1, ?_, by ring⟩
          rw [Matrix.det_fin_two] at hX₂_det; linear_combination -hX₂_det
    obtain ⟨a, b, hab, hkill0, hkill1⟩ := hex_ab
    obtain ⟨Q, hQdet, hQ10, hQ11⟩ := exists_sl2_second_row hab
    have hQX2_row1 : ∀ j : Fin 2, (Q * X₂) 1 j = 0 := fun j ↦ by
      fin_cases j
      · simpa [Matrix.mul_apply, Fin.sum_univ_two, hQ10, hQ11] using hkill0
      · simpa [Matrix.mul_apply, Fin.sum_univ_two, hQ10, hQ11] using hkill1
    -- Use `P = (Qᵀ)⁻¹` so `P⁻¹ᵀ = Q` acts on rows `{2, 3}` while `P` acts on rows `{0, 1}`!
    have hQu : IsUnit Q.det := isUnit_iff_ne_zero.mpr (by rw [hQdet]; exact one_ne_zero)
    have hQTdet : Q.transpose.det = 1 := by rw [Matrix.det_transpose, hQdet]
    have hQTu : IsUnit Q.transpose.det := isUnit_iff_ne_zero.mpr (by rw [hQTdet]; exact one_ne_zero)
    set P : Mat2 K := Q.transpose⁻¹
    have hPdet : P.det = 1 := by
      have : Q.transpose.det * P.det = 1 := by
        rw [← Matrix.det_mul, Matrix.mul_nonsing_inv Q.transpose hQTu, Matrix.det_one]
      simpa [hQTdet] using this
    have hPinvT : P⁻¹.transpose = Q := by
      have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr (by rw [hPdet]; exact one_ne_zero)
      have hPinv : P⁻¹ = Q.transpose := by
        apply Matrix.inv_eq_right_inv
        exact Matrix.nonsing_inv_mul Q.transpose hQTu
      rw [hPinv, Matrix.transpose_transpose]
    obtain ⟨hA, hAstab⟩ := gCongr_sl2_mem_stab_df2 P hPdet
    let gQ := gCongr (block4 P 0 0 P⁻¹.transpose) hA
    -- Undo the `P` action on rows `{0, 1}` by right-multiplying by `block4 P⁻¹ 0 0 1`
    have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr (by rw [hPdet]; exact one_ne_zero)
    have hPinv_det : P⁻¹.det = 1 := by
      have : P.det * P⁻¹.det = 1 := by
        rw [← Matrix.det_mul, Matrix.mul_nonsing_inv P hPu, Matrix.det_one]
      rw [hPdet, one_mul] at this; exact this
    set C₁ : Mat4 K := block4 P⁻¹ 0 0 1
    have hC₁_det : IsUnit C₁.det := by
      have : C₁.det = P⁻¹.det := by simpa [C₁, Matrix.det_one, mul_one] using block4_det_upper P⁻¹ 0 1
      exact isUnit_iff_ne_zero.mpr (by rw [this, hPinv_det]; exact one_ne_zero)
    set L₂ := (gQ.val * L₁) * C₁
    have hnd_gQ : IsNondegenPoint dfSecondHeavenly (gQ.val * L₁) :=
      isNondegenPoint_of_stab isPluckerForm_dfSecondHeavenly hAstab hnd₁
    have hnd₂ : IsNondegenPoint dfSecondHeavenly L₂ := by
      rcases hnd_gQ with ⟨hL, hFL, g, hg, hdet⟩
      refine ⟨isLagrangian_mul_right hL hC₁_det,
        by rw [show L₂ = (gQ.val * L₁) * C₁ from rfl, isPluckerForm_dfSecondHeavenly.mul_right, hFL, mul_zero],
        g, ?_, hdet⟩
      have : Matrix.toRows₂ (g.val * ((gQ.val * L₁) * C₁)) = Matrix.toRows₂ (g.val * (gQ.val * L₁)) * C₁ := by
        rw [← Matrix.mul_assoc]; ext i j; simp [Matrix.toRows₂, Matrix.mul_apply]
      rw [this, hg, Matrix.zero_mul]
    have hX₂_eq : Matrix.toRows₁ L₂ = (block4 P 0 0 Q * Matrix.toRows₁ L₁) * C₁ := by
      have h1 : Matrix.toRows₁ (gQ.val * L₁) = block4 P 0 0 Q * Matrix.toRows₁ L₁ := by
        rw [← hPinvT]
        change Matrix.toRows₁ (Matrix.fromBlocks (block4 P 0 0 P⁻¹.transpose) 0 0 _ * L₁) = _
        conv_lhs => rw [← fromRows_toRows L₁]
        rw [fromBlocks_mul_fromRows]; simp
      have h2 : Matrix.toRows₁ L₂ = Matrix.toRows₁ (gQ.val * L₁) * C₁ := by
        ext i j; simp [L₂, Matrix.toRows₁, Matrix.mul_apply]
      rw [h2, h1]
    have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPu
    have hX₂0 : ∀ j : Fin 4, Matrix.toRows₁ L₂ 0 j = if j = 0 then 1 else 0 := fun j ↦ by
      rw [hX₂_eq]
      fin_cases j
      · have h00 := congrFun (congrFun hPPinv 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h00
        simpa [-Matrix.toRows₁_apply, C₁, block4, Matrix.mul_apply, Fin.sum_univ_four, hX₁0, hX₁1] using h00
      · have h01 := congrFun (congrFun hPPinv 0) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
        simpa [-Matrix.toRows₁_apply, C₁, block4, Matrix.mul_apply, Fin.sum_univ_four, hX₁0, hX₁1] using h01
      · simp [-Matrix.toRows₁_apply, C₁, block4, Matrix.mul_apply, Fin.sum_univ_four, hX₁0, hX₁1]
      · simp [-Matrix.toRows₁_apply, C₁, block4, Matrix.mul_apply, Fin.sum_univ_four, hX₁0, hX₁1]
    have hX₂1 : ∀ j : Fin 4, Matrix.toRows₁ L₂ 1 j = if j = 1 then 1 else 0 := fun j ↦ by
      rw [hX₂_eq]
      fin_cases j
      · have h10 := congrFun (congrFun hPPinv 1) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h10
        simpa [-Matrix.toRows₁_apply, C₁, block4, Matrix.mul_apply, Fin.sum_univ_four, hX₁0, hX₁1] using h10
      · have h11 := congrFun (congrFun hPPinv 1) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h11
        simpa [-Matrix.toRows₁_apply, C₁, block4, Matrix.mul_apply, Fin.sum_univ_four, hX₁0, hX₁1] using h11
      · simp [-Matrix.toRows₁_apply, C₁, block4, Matrix.mul_apply, Fin.sum_univ_four, hX₁0, hX₁1]
      · simp [-Matrix.toRows₁_apply, C₁, block4, Matrix.mul_apply, Fin.sum_univ_four, hX₁0, hX₁1]
    have hX₂32 : Matrix.toRows₁ L₂ 3 2 = 0 := by
      rw [hX₂_eq]
      have h0 := hQX2_row1 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, X₂, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h0
      simpa [C₁, block4, Matrix.mul_apply, Fin.sum_univ_four] using h0
    have hX₂33 : Matrix.toRows₁ L₂ 3 3 = 0 := by
      rw [hX₂_eq]
      have h1 := hQX2_row1 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, X₂, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h1
      simpa [C₁, block4, Matrix.mul_apply, Fin.sum_univ_four] using h1
    by_cases h2z : Matrix.toRows₁ L₂ 2 2 = 0 ∧ Matrix.toRows₁ L₂ 2 3 = 0
    · obtain ⟨U, C₂, hU, hC₂, hchart, hU22, hU23, hU33⟩ :=
        chart_S23_of_reduced_rank2 hnd₂.1 hX₂0 hX₂1 h2z.1 h2z.2 hX₂32 hX₂33
      have ⟨hF0, hdetG⟩ := symbolMat_det_ne_zero_in_chart isPluckerForm_dfSecondHeavenly hnd₂ hU hC₂ hchart
      exact hdetG (df2_S23_det_zero hU hU22 hU23 hU33 hF0)
    · rw [not_and_or] at h2z
      obtain ⟨R, hRdet, hR0, hR1⟩ := exists_sl2_first_row h2z
      have hRu : IsUnit R.det := isUnit_iff_ne_zero.mpr (by rw [hRdet]; exact one_ne_zero)
      have hRinv_det : R⁻¹.det = 1 := by
        have h1 : R.det * R⁻¹.det = 1 := by
          rw [← Matrix.det_mul, Matrix.mul_nonsing_inv R hRu, Matrix.det_one]
        rw [hRdet, one_mul] at h1; exact h1
      set C₂ : Mat4 K := block4 1 0 0 R⁻¹
      have hC₂_det : IsUnit C₂.det := by
        have : C₂.det = R⁻¹.det := by simpa [C₂, Matrix.det_one, one_mul] using block4_det_upper 1 0 R⁻¹
        exact isUnit_iff_ne_zero.mpr (by rw [this, hRinv_det]; exact one_ne_zero)
      set L₃ := L₂ * C₂
      have hnd₃ : IsNondegenPoint dfSecondHeavenly L₃ := by
        rcases hnd₂ with ⟨hL, hFL, g, hg, hdet⟩
        refine ⟨isLagrangian_mul_right hL hC₂_det,
          by rw [show L₃ = L₂ * C₂ from rfl, isPluckerForm_dfSecondHeavenly.mul_right, hFL, mul_zero],
          g, ?_, hdet⟩
        have : Matrix.toRows₂ (g.val * (L₂ * C₂)) = Matrix.toRows₂ (g.val * L₂) * C₂ := by
          rw [← Matrix.mul_assoc]; ext i j; simp [Matrix.toRows₂, Matrix.mul_apply]
        rw [this, hg, Matrix.zero_mul]
      have hX₃_eq : Matrix.toRows₁ L₃ = Matrix.toRows₁ L₂ * C₂ := by
        ext i j; simp [L₃, Matrix.toRows₁, Matrix.mul_apply]
      have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hRu
      have hX₃0 : ∀ j : Fin 4, Matrix.toRows₁ L₃ 0 j = if j = 0 then 1 else 0 := fun j ↦ by
        rw [hX₃_eq]; fin_cases j <;> simp [-Matrix.toRows₁_apply, C₂, block4, Matrix.mul_apply, Fin.sum_univ_four, hX₂0]
      have hX₃1 : ∀ j : Fin 4, Matrix.toRows₁ L₃ 1 j = if j = 1 then 1 else 0 := fun j ↦ by
        rw [hX₃_eq]; fin_cases j <;> simp [-Matrix.toRows₁_apply, C₂, block4, Matrix.mul_apply, Fin.sum_univ_four, hX₂1]
      have hX₃22 : Matrix.toRows₁ L₃ 2 2 = 1 := by
        rw [hX₃_eq]
        have h00 := congrFun (congrFun hRRinv 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hR0, hR1, Matrix.one_apply_eq] at h00
        simpa [C₂, block4, Matrix.mul_apply, Fin.sum_univ_four] using h00
      have hX₃23 : Matrix.toRows₁ L₃ 2 3 = 0 := by
        rw [hX₃_eq]
        have h01 := congrFun (congrFun hRRinv 0) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, hR0, hR1,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
        simpa [C₂, block4, Matrix.mul_apply, Fin.sum_univ_four] using h01
      have hX₃32 : Matrix.toRows₁ L₃ 3 2 = 0 := by
        rw [hX₃_eq]
        simp only [C₂, block4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.one_apply,
          Matrix.zero_apply, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
          Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Fin.zero_eta, Fin.mk_one, hX₂32, hX₂33,
          zero_mul, mul_zero, add_zero]
      have hX₃33 : Matrix.toRows₁ L₃ 3 3 = 0 := by
        rw [hX₃_eq]
        simp only [C₂, block4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.one_apply,
          Matrix.zero_apply, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
          Nat.reduceLT, ↓reduceDIte, Nat.reduceSub, Fin.zero_eta, Fin.mk_one, hX₂32, hX₂33,
          zero_mul, mul_zero, add_zero]
      obtain ⟨U, C₃, hU, hC₃, hchart, hU33⟩ :=
        chart_S3_of_reduced_rank3 hnd₃.1 hX₃0 hX₃1 hX₃22 hX₃23 hX₃32 hX₃33
      have ⟨_, hdetG⟩ := symbolMat_det_ne_zero_in_chart isPluckerForm_dfSecondHeavenly hnd₃ hU hC₃ hchart
      exact hdetG (df2_S3_det_zero hU hU33)

/-- **Transitivity for Second Heavenly (2):** `Stab_{Sp(8, K)}(dfSecondHeavenly)` acts transitively on `X^{nd}`. -/
theorem dfSecondHeavenly_transitive : IsSpTransitive (dfSecondHeavenly (K := K)) := by
  apply isSpTransitive_of_basepoint baseFrame
  intro L hnd
  have hX : IsUnit (Matrix.toRows₁ L).det :=
    isUnit_iff_ne_zero.mpr (dfSecondHeavenly_det_toRows1_ne_zero hnd)
  obtain ⟨hU, hL⟩ := lagrangian_eq_graphFrame_mul hnd.1 hX
  set U := Matrix.toRows₂ L * (Matrix.toRows₁ L)⁻¹
  have hF_U : dfSecondHeavenly (graphFrame U) = 0 := by
    have h1 := hnd.2.1
    rw [hL, isPluckerForm_dfSecondHeavenly.mul_right] at h1
    exact (mul_eq_zero.mp h1).resolve_left hX.ne_zero
  rw [dfSecondHeavenly_graphFrame hU] at hF_U
  set A : Mat4 K := !![1, 0, -U 1 1, U 0 1; 0, 1, U 0 1, -U 0 0; 0, 0, 1, 0; 0, 0, 0, 1]
  have hAdet : A.det = 1 := by simp [A, det_fin_four]
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr (by rw [hAdet]; exact one_ne_zero)
  have hAinv : A⁻¹ = !![1, 0, U 1 1, -U 0 1; 0, 1, -U 0 1, U 0 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_four]
  let g := gCongr A hAu * gTranslate (-U) hU.neg
  have hg_stab : InSpStab dfSecondHeavenly g := by
    refine ⟨1, one_ne_zero, fun L' hL' ↦ ?_⟩
    rw [one_mul]
    have hpl : IsPluckerForm (spPullback g dfSecondHeavenly) :=
      isPluckerForm_dfSecondHeavenly.pullback g
    refine (IsPluckerForm.eq_on_lagrangian_of_eq_on_symm hpl isPluckerForm_dfSecondHeavenly
      fun V hV ↦ ?_) L' hL'
    have hmul : g.val * graphFrame V = graphFrame (A⁻¹.transpose * (V + -U) * A⁻¹) * A := by
      change (gCongr A hAu).val * (gTranslate (-U) hU.neg).val * graphFrame V = _
      rw [Matrix.mul_assoc, gTranslate_mul_graphFrame, gCongr_mul_graphFrame]
    have hWs : (A⁻¹.transpose * (V + -U) * A⁻¹).IsSymm := by
      show (A⁻¹.transpose * (V + -U) * A⁻¹).transpose = _
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, (hV.add hU.neg).eq, Matrix.mul_assoc]
    rw [spPullback, hmul, isPluckerForm_dfSecondHeavenly.mul_right, hAdet, one_mul,
      dfSecondHeavenly_graphFrame hWs, dfSecondHeavenly_graphFrame hV, hAinv]
    have hV01 : V 1 0 = V 0 1 := congrFun (congrFun hV 0) 1
    have hV02 : V 2 0 = V 0 2 := congrFun (congrFun hV 0) 2
    have hV03 : V 3 0 = V 0 3 := congrFun (congrFun hV 0) 3
    have hV12 : V 2 1 = V 1 2 := congrFun (congrFun hV 1) 2
    have hV13 : V 3 1 = V 1 3 := congrFun (congrFun hV 1) 3
    have hU01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
    have hU02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
    have hU03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
    have hU12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    have hU13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.neg_apply,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, hV01, hV02, hV03, hV12, hV13, hU01, hU02, hU03, hU12, hU13]
    linear_combination -hF_U
  refine ⟨g, hg_stab, A * Matrix.toRows₁ L, by rw [Matrix.det_mul]; exact hAu.mul hX, ?_⟩
  conv_lhs => rw [hL]
  change (gCongr A hAu).val * (gTranslate (-U) hU.neg).val * (graphFrame U * Matrix.toRows₁ L) = _
  calc (gCongr A hAu).val * (gTranslate (-U) hU.neg).val * (graphFrame U * Matrix.toRows₁ L)
      = (gCongr A hAu).val * (((gTranslate (-U) hU.neg).val * graphFrame U) * Matrix.toRows₁ L) := by
          simp only [Matrix.mul_assoc]
    _ = ((gCongr A hAu).val * graphFrame 0) * Matrix.toRows₁ L := by
          rw [gTranslate_mul_graphFrame, add_neg_cancel, Matrix.mul_assoc]
    _ = baseFrame * (A * Matrix.toRows₁ L) := by
          rw [gCongr_mul_graphFrame, Matrix.mul_zero, Matrix.zero_mul,
            show graphFrame (0 : Mat4 K) = baseFrame from rfl, Matrix.mul_assoc]

end SecondHeavenly

end Sma4D
