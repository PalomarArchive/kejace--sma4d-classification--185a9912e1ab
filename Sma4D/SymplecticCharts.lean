module

public import Sma4D.SpinorCalculus
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Symplectic group moves, chart existence, and affine Plücker decomposition

Formalizes:
1. Explicit `Sp(8, K)` generators: translations `gTranslate`, congruences `gCongr`,
   shears `gShear`, chirality swap `gTau`, and partial Legendre transforms `gPartialLeg`.
2. Partial Legendre chart existence (`exists_partialLeg_chart`) and transitivity of
   `Sp(8, K)` on `LG(4, 8)` (`exists_sp_to_baseFrame`).
3. Uniqueness of Plücker forms on `LG(4, 8)` from their values on symmetric matrices
   (`IsPluckerForm.eq_on_lagrangian_of_eq_on_symm`).
4. Affine graded decomposition of any Plücker form `IsPluckerForm.affine_decomp` (Lemma 2.1(i)).
5. Existence of a spinor frame for any nondegenerate symmetric `4 × 4` matrix over an
   algebraically closed field of characteristic 0 (`exists_spinor_frame`).
-/

@[expose] public section

namespace Sma4D

open Matrix
open scoped BigOperators

section SymplecticElements

variable {K : Type*} [Field K]

/-- Over a field, a square matrix with injective `mulVec` has unit determinant. -/
theorem isUnit_det_of_injective_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hinj : Function.Injective A.mulVec) : IsUnit A.det := by
  have hlin : Function.Injective (Matrix.toLin' A) := fun v w h ↦ hinj h
  have hbij : Function.Bijective (Matrix.toLin' A) :=
    ⟨hlin, LinearMap.injective_iff_surjective.mp hlin⟩
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) := LinearEquiv.ofBijective (Matrix.toLin' A) hbij
  let B : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' e.symm.toLinearMap
  have hAB : A * B = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply]
    change (Matrix.toLin' A) ((Matrix.toLin' (LinearMap.toMatrix' e.symm.toLinearMap)) v) = v
    rw [Matrix.toLin'_toMatrix']
    exact e.apply_symm_apply v
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)

/-- Translation `U ↦ U + U₀` as an element of `Sp(8, K)`. -/
def gTranslate (U₀ : Mat4 K) (hU₀ : U₀.IsSymm) : symplecticGroup (Fin 4) K :=
  ⟨Matrix.fromBlocks 1 0 U₀ 1, by
    rw [SymplecticGroup.mem_iff']
    simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, hU₀.eq]
    congr 1 <;> simp⟩

/-- Congruence `U ↦ A⁻¹ᵀ U A⁻¹` (`(gCongr A)^* F (U) = det(A) F(A⁻¹ᵀ U A⁻¹)`) in `Sp(8, K)`. -/
noncomputable def gCongr (A : Mat4 K) (hA : IsUnit A.det) : symplecticGroup (Fin 4) K :=
  ⟨Matrix.fromBlocks A 0 0 A⁻¹.transpose, by
    rw [SymplecticGroup.mem_iff']
    have hinvL : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
    have hinvT : A.transpose * A⁻¹.transpose = 1 := by
      rw [← Matrix.transpose_mul, hinvL, Matrix.transpose_one]
    simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.transpose_transpose, Matrix.fromBlocks_multiply]
    congr 1 <;> simp [hinvT, hinvL]⟩

/-- Shear `U ↦ U (1 + S U)⁻¹` in `Sp(8, K)`. -/
def gShear (S : Mat4 K) (hS : S.IsSymm) : symplecticGroup (Fin 4) K :=
  ⟨Matrix.fromBlocks 1 S 0 1, by
    rw [SymplecticGroup.mem_iff']
    simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, hS.eq]
    congr 1 <;> simp⟩

/-- Chirality swap `τ` in `Sp(8, K)`. -/
noncomputable def gTau : symplecticGroup (Fin 4) K :=
  gCongr tauSwap (by rw [tauSwap_det]; exact isUnit_one.neg)

/-- Partial Legendre transform swapping `(x_i, y_i) ↦ (y_i, -x_i)` for `i ∈ S`. -/
def gPartialLeg (S : Finset (Fin 4)) : symplecticGroup (Fin 4) K :=
  let D : Mat4 K := Matrix.diagonal fun i ↦ if i ∈ S then (0 : K) else 1
  let E : Mat4 K := Matrix.diagonal fun i ↦ if i ∈ S then (1 : K) else 0
  ⟨Matrix.fromBlocks D E (-E) D, by
    rw [SymplecticGroup.mem_iff']
    have hD : D.transpose = D := Matrix.diagonal_transpose _
    have hE : E.transpose = E := Matrix.diagonal_transpose _
    have hDE : D * E = 0 := by
      ext i j; simp only [D, E, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        Matrix.zero_apply]
      split_ifs <;> simp_all
    have hED : E * D = 0 := by
      ext i j; simp only [D, E, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        Matrix.zero_apply]
      split_ifs <;> simp_all
    have hD2E2 : D * D + E * E = 1 := by
      ext i j; simp only [D, E, Matrix.add_apply, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs <;> simp_all
    simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.transpose_neg, hD, hE,
      Matrix.fromBlocks_multiply]
    congr 1
    · simp [hDE, hED]
    · simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.mul_one]
      rw [Matrix.neg_mul, Matrix.neg_mul, ← neg_add, add_comm, hD2E2]
    · simp [hD2E2]
    · simp [hDE, hED]⟩

lemma fromBlocks_mul_fromRows (A B C D X Y : Mat4 K) :
    Matrix.fromBlocks A B C D * Matrix.fromRows X Y =
      Matrix.fromRows (A * X + B * Y) (C * X + D * Y) := by
  ext (i | i) j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]

lemma fromRows_mul (X Y A : Mat4 K) :
    Matrix.fromRows X Y * A = Matrix.fromRows (X * A) (Y * A) := by
  ext (i | i) j <;>
    simp [Matrix.mul_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]

omit [Field K] in
lemma fromRows_toRows (L : Frame4 K) :
    Matrix.fromRows (Matrix.toRows₁ L) (Matrix.toRows₂ L) = L := by
  ext (i | i) j <;>
    simp [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.toRows₁, Matrix.toRows₂]

theorem gTranslate_mul_graphFrame (U₀ U : Mat4 K) (hU₀ : U₀.IsSymm) :
    (gTranslate U₀ hU₀).val * graphFrame U = graphFrame (U + U₀) := by
  simp only [gTranslate, graphFrame, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul,
    add_zero, Matrix.mul_one, add_comm U₀ U]

theorem gCongr_mul_graphFrame (A U : Mat4 K) (hA : IsUnit A.det) :
    (gCongr A hA).val * graphFrame U = graphFrame (A⁻¹.transpose * U * A⁻¹) * A := by
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  simp only [gCongr, graphFrame, fromBlocks_mul_fromRows, fromRows_mul, Matrix.mul_one,
    Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_assoc, hinv]

theorem gShear_mul_graphFrame (S U : Mat4 K) (hS : S.IsSymm) :
    (gShear S hS).val * graphFrame U = Matrix.fromRows (1 + S * U) U := by
  simp only [gShear, graphFrame, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul,
    zero_add]

theorem isLagrangian_graphFrame {U : Mat4 K} (hU : U.IsSymm) :
    IsLagrangian (graphFrame U) := by
  constructor
  · intro v w hvw
    ext i
    have h := congrFun hvw (Sum.inl i)
    simp only [graphFrame, Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inl, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    exact h
  · have hmul : (graphFrame U).transpose * Matrix.J (Fin 4) K * graphFrame U = U.transpose - U := by
      have h1 : (graphFrame U).transpose * Matrix.J (Fin 4) K =
          Matrix.fromCols U.transpose (-1) := by
        ext a (b | b) <;>
          simp [graphFrame, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks,
            Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl,
            Matrix.fromCols_apply_inr, Matrix.one_apply, eq_comm]
      rw [h1]
      ext a b
      simp [graphFrame, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
        Matrix.one_apply, sub_eq_add_neg]
    rw [hmul, hU.eq, sub_self]

theorem isLagrangian_mul_sp (g : symplecticGroup (Fin 4) K) {L : Frame4 K}
    (hL : IsLagrangian L) : IsLagrangian (g.val * L) := by
  constructor
  · intro v w hvw
    apply hL.1
    have hinv : g⁻¹.val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
    have h1 := congrArg g⁻¹.val.mulVec hvw
    simp only [Matrix.mulVec_mulVec] at h1
    rw [← Matrix.mul_assoc, hinv, Matrix.one_mul] at h1
    exact h1
  · have hsp : g.val.transpose * Matrix.J (Fin 4) K * g.val = Matrix.J (Fin 4) K :=
      SymplecticGroup.mem_iff'.mp g.prop
    calc (g.val * L).transpose * Matrix.J (Fin 4) K * (g.val * L)
        = L.transpose * (g.val.transpose * Matrix.J (Fin 4) K * g.val) * L := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = L.transpose * Matrix.J (Fin 4) K * L := by rw [hsp]
      _ = 0 := hL.2

theorem isLagrangian_mul_right {L : Frame4 K} (hL : IsLagrangian L) {A : Mat4 K}
    (hA : IsUnit A.det) : IsLagrangian (L * A) := by
  constructor
  · intro v w hvw
    have hAv : A.mulVec v = A.mulVec w := hL.1 (by simpa [Matrix.mulVec_mulVec] using hvw)
    have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
    have := congrArg A⁻¹.mulVec hAv
    simpa [Matrix.mulVec_mulVec, hinv] using this
  · calc (L * A).transpose * Matrix.J (Fin 4) K * (L * A)
        = A.transpose * (L.transpose * Matrix.J (Fin 4) K * L) * A := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hL.2, Matrix.mul_zero, Matrix.zero_mul]

/-- Auxiliary identity: `Lᵀ J L = Yᵀ X - Xᵀ Y` for any frame `L`. -/
theorem frame_symp_form (L : Frame4 K) :
    L.transpose * Matrix.J (Fin 4) K * L =
      (Matrix.toRows₂ L).transpose * Matrix.toRows₁ L -
        (Matrix.toRows₁ L).transpose * Matrix.toRows₂ L := by
  have h1 : L.transpose * Matrix.J (Fin 4) K =
      Matrix.fromCols (Matrix.toRows₂ L).transpose (-(Matrix.toRows₁ L).transpose) := by
    ext a (b | b) <;>
      simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.toRows₁, Matrix.toRows₂,
        Matrix.one_apply]
  rw [h1]
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, Matrix.toRows₁, Matrix.toRows₂, sub_eq_add_neg]

/-- If `L` is Lagrangian and its top block `X` is invertible, then `L = graphFrame (Y * X⁻¹) * X`
and `Y * X⁻¹` is symmetric. -/
theorem lagrangian_eq_graphFrame_mul {L : Frame4 K} (hL : IsLagrangian L)
    (hX : IsUnit (Matrix.toRows₁ L).det) :
    let X := Matrix.toRows₁ L
    let Y := Matrix.toRows₂ L
    (Y * X⁻¹).IsSymm ∧ L = graphFrame (Y * X⁻¹) * X := by
  intro X Y
  have hXXinv : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hX
  have hXinvX : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hX
  have hXTY : X.transpose * Y = Y.transpose * X := by
    have h := hL.2
    rw [frame_symp_form] at h
    exact (sub_eq_zero.mp h).symm
  constructor
  · show (Y * X⁻¹).transpose = Y * X⁻¹
    rw [Matrix.transpose_mul]
    calc X⁻¹.transpose * Y.transpose
        = X⁻¹.transpose * (Y.transpose * X) * X⁻¹ := by
          simp only [Matrix.mul_assoc, hXXinv, Matrix.mul_one]
      _ = X⁻¹.transpose * (X.transpose * Y) * X⁻¹ := by rw [← hXTY]
      _ = (X⁻¹.transpose * X.transpose) * (Y * X⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Y * X⁻¹ := by
          rw [← Matrix.transpose_mul, hXXinv, Matrix.transpose_one, Matrix.one_mul]
  · rw [graphFrame, fromRows_mul, Matrix.one_mul, Matrix.mul_assoc, hXinvX, Matrix.mul_one]
    exact (fromRows_toRows L).symm

theorem toRows₂_zero_iff_eq_baseFrame_mul {L : Frame4 K} (hL : IsLagrangian L)
    (h2 : Matrix.toRows₂ L = 0) :
    IsUnit (Matrix.toRows₁ L).det ∧ L = baseFrame * Matrix.toRows₁ L := by
  have h1inj : Function.Injective (Matrix.toRows₁ L).mulVec := by
    intro v w hvw
    apply hL.1
    ext (i | i)
    · exact congrFun hvw i
    · have hi : ∀ u : Vec4 K, L.mulVec u (Sum.inr i) = 0 := fun u ↦ by
        simp only [Matrix.mulVec, dotProduct]
        have : ∀ j, L (Sum.inr i) j = 0 := fun j ↦ congrFun (congrFun h2 i) j
        simp [this]
      rw [hi v, hi w]
  refine ⟨isUnit_det_of_injective_mulVec h1inj, ?_⟩
  rw [baseFrame, graphFrame, fromRows_mul, Matrix.one_mul, Matrix.zero_mul, ← h2]
  exact (fromRows_toRows L).symm

end SymplecticElements

/-! ## Partial Legendre chart existence and uniqueness of Plücker forms on `LG(4, 8)` -/

section ChartExistence

variable {K : Type*} [Field K]

/-- Every Lagrangian frame `L` admits a subset `S ⊆ Fin 4` such that the partial Legendre
transform `gPartialLeg S * L` has invertible top block `X'` and `U'_{S, S} = 0`. -/
theorem exists_partialLeg_chart {L : Frame4 K} (hL : IsLagrangian L) :
    ∃ S : Finset (Fin 4),
      let L' := (gPartialLeg S).val * L
      IsUnit (Matrix.toRows₁ L').det ∧
      ∀ i ∈ S, ∀ j ∈ S, (Matrix.toRows₂ L' * (Matrix.toRows₁ L')⁻¹) i j = 0 := by
  classical
  let X := Matrix.toRows₁ L
  let Y := Matrix.toRows₂ L
  let P (I : Finset (Fin 4)) : Prop := LinearIndependent K (fun i : I ↦ X i.1)
  have hP0 : P ∅ := linearIndependent_empty_type
  obtain ⟨I, hI, hImax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP0⟩⟩
  have hPI : LinearIndependent K (fun i : I ↦ X i.1) := (Finset.mem_filter.mp hI).2
  have hspan : ∀ j : Fin 4, ∃ c : Fin 4 → K, X j = ∑ i ∈ I, c i • X i := by
    intro j
    by_cases hj : j ∈ I
    · refine ⟨fun i ↦ if i = j then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hnot; exact (hnot hj).elim
    · by_contra hnot
      let J : Finset (Fin 4) := insert j I
      have hPI' : P J := by
        show LinearIndependent K (fun i : J ↦ X i.1)
        rw [Fintype.linearIndependent_iff]
        intro g hsg
        let gj : K := g ⟨j, Finset.mem_insert_self j I⟩
        let gI : Fin 4 → K := fun i ↦ if h : i ∈ I then g ⟨i, Finset.mem_insert_of_mem h⟩ else 0
        have hsplit : gj • X j + ∑ i ∈ I, gI i • X i = 0 := by
          rw [← hsg]
          have h1 : ∑ x : J, g x • X x.1 =
              ∑ i ∈ J, (if h : i ∈ J then g ⟨i, h⟩ else 0) • X i := by
            rw [← Finset.sum_attach J]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [i.2]
          rw [h1, Finset.sum_insert hj]
          simp only [J, Finset.mem_insert_self, dite_true, gj]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [gI, hi, Finset.mem_insert_of_mem hi]
        by_cases hgj : gj = 0
        · have hsumI : ∑ i : I, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • X i.1 = 0 := by
            rw [hgj, zero_smul, zero_add] at hsplit
            rw [← hsplit, ← Finset.sum_attach I]
            refine Finset.sum_congr rfl fun i _ ↦ by simp [gI, i.2]
          have hzeroI := Fintype.linearIndependent_iff.mp hPI
            (fun i : I ↦ g ⟨i.1, Finset.mem_insert_of_mem i.2⟩) hsumI
          intro x
          by_cases hxj : x.1 = j
          · have : x = ⟨j, Finset.mem_insert_self j I⟩ := Subtype.ext hxj
            rw [this]; exact hgj
          · have hxI : x.1 ∈ I := (Finset.mem_insert.mp x.2).resolve_left hxj
            exact hzeroI ⟨x.1, hxI⟩
        · exfalso; apply hnot
          refine ⟨fun i ↦ -(gj⁻¹ * gI i), ?_⟩
          have h1 : gj • X j = -(∑ i ∈ I, gI i • X i) := eq_neg_of_add_eq_zero_left hsplit
          have h2 : X j = gj⁻¹ • (-(∑ i ∈ I, gI i • X i)) := by
            rw [← h1, inv_smul_smul₀ hgj]
          rw [h2, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, neg_smul]
      have hle := hImax J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPI'⟩)
      rw [Finset.card_insert_of_notMem hj] at hle
      omega
  let S : Finset (Fin 4) := Iᶜ
  set L' := (gPartialLeg S).val * L
  set X' := Matrix.toRows₁ L'
  set Y' := Matrix.toRows₂ L'
  have hX'row : ∀ i : Fin 4, X' i = if i ∈ S then Y i else X i := fun i ↦ by
    ext k
    simp only [X', L', gPartialLeg, X, Y, Matrix.toRows₁, Matrix.toRows₂, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.diagonal_apply]
    simp only [ite_mul, zero_mul, one_mul]
    split_ifs <;> simp
  have hY'row : ∀ i : Fin 4, Y' i = if i ∈ S then -X i else Y i := fun i ↦ by
    ext k
    simp only [Y', L', gPartialLeg, X, Y, Matrix.toRows₁, Matrix.toRows₂, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.diagonal_apply, Matrix.neg_apply]
    simp only [ite_mul, neg_mul, zero_mul, one_mul]
    split_ifs <;> simp
  have hXTY : X.transpose * Y = Y.transpose * X := by
    have h := hL.2
    rw [frame_symp_form] at h
    exact (sub_eq_zero.mp h).symm
  have hX'unit : IsUnit X'.det := by
    apply isUnit_det_of_injective_mulVec
    intro v w hvw
    have hv0 : X'.mulVec (v - w) = 0 := by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hvw
    set u := v - w
    have hXu : X.mulVec u = 0 := by
      ext j
      obtain ⟨c, hc⟩ := hspan j
      have : X.mulVec u j = ∑ i ∈ I, c i * (X.mulVec u i) := by
        simp only [Matrix.mulVec, dotProduct, hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      rw [this]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hiS : i ∉ S := by simp [S, hi]
      have h0 : X'.mulVec u i = 0 := congrFun hv0 i
      have hXi : X' i = X i := by simp [hX'row i, hiS]
      have : X.mulVec u i = 0 := by simpa [Matrix.mulVec, hXi] using h0
      rw [this, mul_zero]
    have hYuS : ∀ i ∈ S, Y.mulVec u i = 0 := fun i hi ↦ by
      have h0 : X'.mulVec u i = 0 := congrFun hv0 i
      have hYi : X' i = Y i := by simp [hX'row i, hi]
      simpa [Matrix.mulVec, hYi] using h0
    have hXTYu : X.transpose.mulVec (Y.mulVec u) = 0 := by
      rw [Matrix.mulVec_mulVec, hXTY, ← Matrix.mulVec_mulVec, hXu, Matrix.mulVec_zero]
    have hYuI : ∀ i ∈ I, Y.mulVec u i = 0 := by
      have hsum : ∑ i : I, (Y.mulVec u i.1) • X i.1 = 0 := by
        ext k
        have hk := congrFun hXTYu k
        have hk' : ∑ i : Fin 4, Y.mulVec u i * X i k = 0 := by
          simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
            mul_comm] using hk
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [Finset.sum_coe_sort I (fun i ↦ Y.mulVec u i * X i k), ← hk']
        refine Finset.sum_subset (Finset.subset_univ I) fun i _ hiI ↦ ?_
        have hiS : i ∈ S := by simp [S, hiI]
        rw [hYuS i hiS, zero_mul]
      have := Fintype.linearIndependent_iff.mp hPI (fun i : I ↦ Y.mulVec u i.1) hsum
      intro i hi
      exact this ⟨i, hi⟩
    have hYu : Y.mulVec u = 0 := by
      ext i
      by_cases hi : i ∈ I
      · exact hYuI i hi
      · exact hYuS i (by simp [S, hi])
    have hLu : L.mulVec u = 0 := by
      ext (i | i)
      · exact congrFun hXu i
      · exact congrFun hYu i
    have hu0 : u = 0 := hL.1 (by simpa [Matrix.mulVec_zero] using hLu)
    exact sub_eq_zero.mp hu0
  refine ⟨S, hX'unit, fun i hi j hj ↦ ?_⟩
  obtain ⟨c, hc⟩ := hspan i
  have hYi : Y' i = ∑ k ∈ I, (-c k) • X' k := by
    have hYi' : Y' i = -X i := by simp [hY'row i, hi]
    rw [hYi', hc, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkS : k ∉ S := by simp [S, hk]
    have hXk : X' k = X k := by simp [hX'row k, hkS]
    rw [hXk, neg_smul]
  have hmul : (Y' * X'⁻¹) i j = ∑ k ∈ I, (-c k) * (X' * X'⁻¹) k j := by
    simp only [Matrix.mul_apply, hYi, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [hmul, Matrix.mul_nonsing_inv X' hX'unit]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkj : k ≠ j := fun h ↦ by
    have : j ∉ S := by simp [S, ← h, hk]
    exact this hj
  simp [hkj]

/-- Transitivity of `Sp(8, K)` on `LG(4, 8)`: every Lagrangian frame `L` can be moved to
the base plane `L₀` (i.e. `toRows₂ (g * L) = 0`). -/
theorem exists_sp_to_baseFrame {L : Frame4 K} (hL : IsLagrangian L) :
    ∃ g : symplecticGroup (Fin 4) K, Matrix.toRows₂ (g.val * L) = 0 := by
  obtain ⟨S, hunit, _⟩ := exists_partialLeg_chart hL
  let g₁ := gPartialLeg (K := K) S
  have hL₁ : IsLagrangian (g₁.val * L) := isLagrangian_mul_sp g₁ hL
  obtain ⟨hUsym, hL₁eq⟩ := lagrangian_eq_graphFrame_mul hL₁ hunit
  let U := Matrix.toRows₂ (g₁.val * L) * (Matrix.toRows₁ (g₁.val * L))⁻¹
  refine ⟨gTranslate (-U) hUsym.neg * g₁, ?_⟩
  have hmul : (gTranslate (-U) hUsym.neg * g₁).val * L =
      (gTranslate (-U) hUsym.neg).val * (g₁.val * L) := by
    simp [Matrix.mul_assoc]
  have htr : (gTranslate (-U) hUsym.neg).val * (g₁.val * L) =
      graphFrame 0 * Matrix.toRows₁ (g₁.val * L) := by
    calc (gTranslate (-U) hUsym.neg).val * (g₁.val * L)
        = (gTranslate (-U) hUsym.neg).val * (graphFrame U * Matrix.toRows₁ (g₁.val * L)) :=
          congrArg ((gTranslate (-U) hUsym.neg).val * ·) hL₁eq
      _ = ((gTranslate (-U) hUsym.neg).val * graphFrame U) * Matrix.toRows₁ (g₁.val * L) := by
          rw [Matrix.mul_assoc]
      _ = graphFrame (U + -U) * Matrix.toRows₁ (g₁.val * L) := by
          rw [gTranslate_mul_graphFrame]
      _ = graphFrame 0 * Matrix.toRows₁ (g₁.val * L) := by rw [add_neg_cancel]
  rw [hmul, htr]
  ext i j
  simp [graphFrame, Matrix.toRows₂, Matrix.fromRows_apply_inr, Matrix.mul_apply]

/-- A univariate polynomial of degree `≤ 4` over a field that vanishes at `5` distinct points
vanishes at `0`. -/
theorem poly4_zero_of_five_roots {p : K → K} {c₀ c₁ c₂ c₃ c₄ : K}
    (hp : ∀ t : K, p t = c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4)
    {t₁ t₂ t₃ t₄ t₅ : K}
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h14 : t₁ ≠ t₄) (h15 : t₁ ≠ t₅)
    (h23 : t₂ ≠ t₃) (h24 : t₂ ≠ t₄) (h25 : t₂ ≠ t₅)
    (h34 : t₃ ≠ t₄) (h35 : t₃ ≠ t₅) (h45 : t₄ ≠ t₅)
    (r1 : p t₁ = 0) (r2 : p t₂ = 0) (r3 : p t₃ = 0) (r4 : p t₄ = 0) (r5 : p t₅ = 0) :
    c₀ = 0 := by
  classical
  open Polynomial in
  let P : Polynomial K :=
    C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 + C c₄ * X ^ 4
  have heval : ∀ t : K, P.eval t = p t := fun t ↦ by
    simp only [P, eval_add, eval_mul, eval_C, eval_X, eval_pow, hp]
  have hdeg : P.natDegree ≤ 4 := by
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
        · refine le_trans (natDegree_add_le _ _) (max_le (by simp) ?_)
          exact le_trans (natDegree_C_mul_le _ _) (by simp)
        · exact le_trans (natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (natDegree_C_mul_le _ _) (by simp)
  have hP0 : P = 0 := by
    by_contra hne
    have hcard : P.roots.card ≤ 4 := le_trans (Polynomial.card_roots' P) hdeg
    let s : Finset K := {t₁, t₂, t₃, t₄, t₅}
    have hscard : s.card = 5 := by
      simp [s, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
    have hsub : s.val ≤ P.roots := by
      rw [Multiset.le_iff_subset s.nodup]
      intro x hx
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      simp only [s, Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rw [heval] <;> assumption
    have hle5 : 5 ≤ P.roots.card := by
      calc 5 = s.card := hscard.symm
        _ = s.val.card := rfl
        _ ≤ P.roots.card := Multiset.card_le_card hsub
    omega
  have := congrArg (fun q ↦ q.eval 0) hP0
  simpa [P] using this

/-- Every `frameMinor r (L₀ + t • L₁)` is a polynomial of degree `≤ 4` in `t`. -/
theorem frameMinor_linear_poly4 (r : Fin 4 → Fin 8) (L₀ L₁ : Frame4 K) :
    ∃ c₀ c₁ c₂ c₃ c₄ : K, ∀ t : K,
      frameMinor r (L₀ + t • L₁) = c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 := by
  let A : Mat4 K := L₀.submatrix (fun i ↦ rowIdx (r i)) id
  let B : Mat4 K := L₁.submatrix (fun i ↦ rowIdx (r i)) id
  have hsub : ∀ t : K, (L₀ + t • L₁).submatrix (fun i ↦ rowIdx (r i)) id = A + t • B := fun t ↦ by
    ext i j; simp [A, B]
  let M : Matrix (Fin 4) (Fin 4) (Polynomial K) :=
    Matrix.of fun i j ↦ Polynomial.C (A i j) + Polynomial.C (B i j) * Polynomial.X
  let P : Polynomial K := M.det
  have heval : ∀ t : K, frameMinor r (L₀ + t • L₁) = P.eval t := fun t ↦ by
    rw [frameMinor, hsub t]
    have hmap : (Polynomial.evalRingHom t).mapMatrix M = A + t • B := by
      ext i j; simp [M]; ring
    rw [← hmap]
    exact (RingHom.map_det (Polynomial.evalRingHom t) M).symm
  have hdeg : P.natDegree ≤ 4 := by
    rw [show P = M.det from rfl, Matrix.det_apply']
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    have hsign : ((Equiv.Perm.sign σ : ℤ) : Polynomial K).natDegree = 0 := by simp
    rw [hsign, zero_add]
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have h1 : ∀ i : Fin 4, (M (σ i) i).natDegree ≤ 1 := fun i ↦ by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    calc ∑ i : Fin 4, (M (σ i) i).natDegree ≤ ∑ _i : Fin 4, 1 :=
          Finset.sum_le_sum fun i _ ↦ h1 i
      _ = 4 := by simp
  refine ⟨P.coeff 0, P.coeff 1, P.coeff 2, P.coeff 3, P.coeff 4, fun t ↦ ?_⟩
  rw [heval t, Polynomial.eval_eq_sum_range' (n := 5) (Nat.lt_succ_of_le hdeg)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  ring

/-- Every Plücker form `F` restricts on any affine line `L₀ + t • L₁` to a degree-`≤ 4` polynomial. -/
theorem IsPluckerForm.linear_poly4 {F : Frame4 K → K} (hF : IsPluckerForm F)
    (L₀ L₁ : Frame4 K) :
    ∃ c₀ c₁ c₂ c₃ c₄ : K, ∀ t : K,
      F (L₀ + t • L₁) = c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 := by
  rcases hF with ⟨terms, hterms⟩
  induction terms generalizing F with
  | nil =>
    exact ⟨0, 0, 0, 0, 0, fun t ↦ by simp [hterms]⟩
  | cons u us ih =>
    obtain ⟨a₀, a₁, a₂, a₃, a₄, ha⟩ := frameMinor_linear_poly4 u.2 L₀ L₁
    obtain ⟨b₀, b₁, b₂, b₃, b₄, hb⟩ :=
      ih (F := fun L ↦ (us.map fun v ↦ v.1 * frameMinor v.2 L).sum) (fun _ ↦ rfl)
    refine ⟨u.1 * a₀ + b₀, u.1 * a₁ + b₁, u.1 * a₂ + b₂, u.1 * a₃ + b₃, u.1 * a₄ + b₄, fun t ↦ ?_⟩
    rw [hterms, List.map_cons, List.sum_cons, ha t, hb t]
    ring

/-- Two Plücker forms agreeing on all symmetric matrices `graphFrame U` agree on EVERY
Lagrangian frame `L ∈ LG(4, 8)`. -/
theorem IsPluckerForm.eq_on_lagrangian_of_eq_on_symm [CharZero K] {F₁ F₂ : Frame4 K → K}
    (hF₁ : IsPluckerForm F₁) (hF₂ : IsPluckerForm F₂)
    (heq : ∀ U : Mat4 K, U.IsSymm → F₁ (graphFrame U) = F₂ (graphFrame U)) :
    ∀ L : Frame4 K, IsLagrangian L → F₁ L = F₂ L := by
  classical
  intro L hL
  obtain ⟨S, hunit, _⟩ := exists_partialLeg_chart hL
  let D : Mat4 K := Matrix.diagonal fun i ↦ if i ∈ S then (1 : K) else 0
  have hD : D.IsSymm := Matrix.diagonal_transpose _
  let X := Matrix.toRows₁ L
  let Y := Matrix.toRows₂ L
  let M : Matrix (Fin 4) (Fin 4) (Polynomial K) :=
    Matrix.of fun i j ↦ Polynomial.C (X i j) + Polynomial.C ((D * Y) i j) * Polynomial.X
  let q : Polynomial K := M.det
  have hq_eval : ∀ t : K, q.eval t = (X + t • (D * Y)).det := fun t ↦ by
    have hmap : (Polynomial.evalRingHom t).mapMatrix M = X + t • (D * Y) := by
      ext i j; simp [M]; ring
    rw [← hmap]
    exact RingHom.map_det (Polynomial.evalRingHom t) M
  have hq_ne : q ≠ 0 := by
    have hcoeff : q.coeff S.card = (Matrix.toRows₁ ((gPartialLeg S).val * L)).det := by
      have hM_row : ∀ i j, M i j = if i ∈ S then Polynomial.C (X i j) + Polynomial.C (Y i j) * Polynomial.X
          else Polynomial.C (X i j) := fun i j ↦ by
        simp only [M, Matrix.of_apply, D, Matrix.diagonal_mul]
        split_ifs <;> simp
      have hX' : ∀ i j, Matrix.toRows₁ ((gPartialLeg S).val * L) i j =
          if i ∈ S then Y i j else X i j := fun i j ↦ by
        simp only [gPartialLeg, X, Y, Matrix.toRows₁, Matrix.toRows₂, Matrix.mul_apply,
          Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
          Matrix.diagonal_apply]
        simp only [ite_mul, zero_mul, one_mul]
        split_ifs <;> simp
      simp only [q, Matrix.det_apply']
      rw [← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_intCast_mul]
      congr 1
      have hreidx : ∀ (f : Fin 4 → Fin 4 → Polynomial K),
          (∏ i : Fin 4, f (σ i) i) = ∏ k : Fin 4, f k (σ.symm k) := fun f ↦
        Fintype.prod_equiv σ _ _ fun i ↦ by simp
      have hreidxK : ∀ (f : Fin 4 → Fin 4 → K),
          (∏ i : Fin 4, f (σ i) i) = ∏ k : Fin 4, f k (σ.symm k) := fun f ↦
        Fintype.prod_equiv σ _ _ fun i ↦ by simp
      rw [hreidx M, hreidxK (Matrix.toRows₁ ((gPartialLeg S).val * L))]
      rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_mul_prod_compl S]
      have hcompl : ∏ k ∈ Sᶜ, M k (σ.symm k) = Polynomial.C (∏ k ∈ Sᶜ, X k (σ.symm k)) := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        simp [hM_row, Finset.mem_compl.mp hk]
      have hcomplK : ∏ k ∈ Sᶜ, Matrix.toRows₁ ((gPartialLeg S).val * L) k (σ.symm k) =
          ∏ k ∈ Sᶜ, X k (σ.symm k) :=
        Finset.prod_congr rfl fun k hk ↦ by rw [hX']; simp [Finset.mem_compl.mp hk]
      have hSK : ∏ k ∈ S, Matrix.toRows₁ ((gPartialLeg S).val * L) k (σ.symm k) =
          ∏ k ∈ S, Y k (σ.symm k) :=
        Finset.prod_congr rfl fun k hk ↦ by rw [hX']; simp [hk]
      rw [hcompl, hcomplK, hSK, Polynomial.coeff_mul_C]
      congr 1
      have hprod_lin : ∀ (T : Finset (Fin 4)) (a b : Fin 4 → K),
          (∏ k ∈ T, (Polynomial.C (a k) + Polynomial.C (b k) * Polynomial.X)).coeff T.card =
            ∏ k ∈ T, b k := by
        intro T a b
        induction T using Finset.induction_on with
        | empty => simp
        | @insert x T hx ih =>
          rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, Finset.prod_insert hx]
          set Q : Polynomial K := ∏ k ∈ T, (Polynomial.C (a k) + Polynomial.C (b k) * Polynomial.X)
          have hQdeg : Q.natDegree ≤ T.card := by
            have h1 : ∀ k ∈ T,
                (Polynomial.C (a k) + Polynomial.C (b k) * Polynomial.X).natDegree ≤ 1 := fun k _ ↦ by
              refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
              exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
            exact le_trans (Polynomial.natDegree_prod_le _ _)
              (le_trans (Finset.sum_le_sum h1) (by simp))
          rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hQdeg), mul_zero, zero_add]
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih]
      have hSM : ∏ k ∈ S, M k (σ.symm k) =
          ∏ k ∈ S, (Polynomial.C (X k (σ.symm k)) + Polynomial.C (Y k (σ.symm k)) * Polynomial.X) :=
        Finset.prod_congr rfl fun k hk ↦ by simp [hM_row, hk]
      rw [hSM]
      exact hprod_lin S (fun k ↦ X k (σ.symm k)) (fun k ↦ Y k (σ.symm k))
    intro hq0
    rw [hq0, Polynomial.coeff_zero] at hcoeff
    exact hunit.ne_zero hcoeff.symm
  have hinf : Set.Infinite { t : K | q.eval t ≠ 0 } := by
    have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
    have hfin : { t : K | q.eval t = 0 }.Finite := by
      have : { t : K | q.eval t = 0 } ⊆ ↑q.roots.toFinset := fun t ht ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
        exact ht
      exact (Finset.finite_toSet _).subset this
    refine (Set.infinite_univ.sdiff hfin).mono ?_
    intro t ht
    exact ht.2
  obtain ⟨t₁, ht₁, _⟩ := hinf.exists_notMem_finset ∅
  obtain ⟨t₂, ht₂, h2not⟩ := hinf.exists_notMem_finset {t₁}
  obtain ⟨t₃, ht₃, h3not⟩ := hinf.exists_notMem_finset {t₁, t₂}
  obtain ⟨t₄, ht₄, h4not⟩ := hinf.exists_notMem_finset {t₁, t₂, t₃}
  obtain ⟨t₅, ht₅, h5not⟩ := hinf.exists_notMem_finset {t₁, t₂, t₃, t₄}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2not h3not h4not h5not
  have hshear_mul : ∀ t : K,
      (gShear (t • D) (hD.smul t)).val * L = Matrix.fromRows (X + t • (D * Y)) Y := fun t ↦ by
    conv_lhs => rw [← fromRows_toRows L]
    simp only [gShear, X, Y, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, zero_add,
      Matrix.smul_mul]
  have hval : ∀ t : K, q.eval t ≠ 0 →
      F₁ ((gShear (t • D) (hD.smul t)).val * L) = F₂ ((gShear (t • D) (hD.smul t)).val * L) := by
    intro t ht
    let g := gShear (t • D) (hD.smul t)
    have hLt : IsLagrangian (g.val * L) := isLagrangian_mul_sp g hL
    have htop : Matrix.toRows₁ (g.val * L) = X + t • (D * Y) := by
      rw [hshear_mul t]; rfl
    have hXt : IsUnit (Matrix.toRows₁ (g.val * L)).det := by
      rw [htop, ← hq_eval t]
      exact isUnit_iff_ne_zero.mpr ht
    obtain ⟨hUsym, hLteq⟩ := lagrangian_eq_graphFrame_mul hLt hXt
    rw [hLteq, hF₁.mul_right, hF₂.mul_right, heq _ hUsym]
  let L₁ : Frame4 K := Matrix.fromRows (D * Y) 0
  have hline : ∀ t : K, (gShear (t • D) (hD.smul t)).val * L = L + t • L₁ := fun t ↦ by
    rw [hshear_mul t]
    ext (i | i) j <;>
      simp [L₁, X, Y, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
        Matrix.toRows₁, Matrix.toRows₂]
  obtain ⟨a₀, a₁, a₂, a₃, a₄, ha⟩ := hF₁.linear_poly4 L L₁
  obtain ⟨b₀, b₁, b₂, b₃, b₄, hb⟩ := hF₂.linear_poly4 L L₁
  have hdiff : ∀ t : K, F₁ (L + t • L₁) - F₂ (L + t • L₁) =
      (a₀ - b₀) + (a₁ - b₁) * t + (a₂ - b₂) * t ^ 2 + (a₃ - b₃) * t ^ 3 + (a₄ - b₄) * t ^ 4 :=
    fun t ↦ by rw [ha t, hb t]; ring
  have hroot : ∀ t : K, q.eval t ≠ 0 → F₁ (L + t • L₁) - F₂ (L + t • L₁) = 0 := fun t ht ↦ by
    rw [← hline t]; exact sub_eq_zero.mpr (hval t ht)
  have hc0 : a₀ - b₀ = 0 := poly4_zero_of_five_roots hdiff
    (Ne.symm h2not) (Ne.symm h3not.1) (Ne.symm h4not.1) (Ne.symm h5not.1)
    (Ne.symm h3not.2) (Ne.symm h4not.2.1) (Ne.symm h5not.2.1)
    (Ne.symm h4not.2.2) (Ne.symm h5not.2.2.1) (Ne.symm h5not.2.2.2)
    (hroot t₁ ht₁) (hroot t₂ ht₂) (hroot t₃ ht₃) (hroot t₄ ht₄) (hroot t₅ ht₅)
  have h0 := hdiff 0
  rw [zero_smul, add_zero] at h0
  have : F₁ L - F₂ L = 0 := by linear_combination h0 + hc0
  exact sub_eq_zero.mp this

end ChartExistence

/-! ## Affine graded decomposition of Plücker forms (Lemma 2.1(i)) -/

section AffineDecomp

variable {K : Type*} [Field K] [CharZero K]

/-- Every `4 × 4` minor of `graphFrame U` decomposes on symmetric matrices `U` into
degrees `0, 1, 2, 3, 4`: `c₀ + tr(G U) + W_M + W̃_A + R_S + tr(C adj U) + c₄ det U`. -/
theorem frameMinor_affine_decomp (r : Fin 4 → Fin 8) :
    ∃ (c₀ c₄ : K) (G S C : Mat4 K) (M A : BinaryQuartic K),
      G.IsSymm ∧ S.IsSymm ∧ C.IsSymm ∧
      ∀ U : Mat4 K, U.IsSymm →
        frameMinor r (graphFrame U) =
          c₀ + (G * U).trace + halfWeylForm M U + oppHalfWeylForm A U + ricciForm S U
            + (C * U.adjugate).trace + c₄ * U.det := by
  have hscale : ∀ {f : Mat4 K → K} (α : K),
      (∃ (c₀ c₄ : K) (G S C : Mat4 K) (M A : BinaryQuartic K),
        G.IsSymm ∧ S.IsSymm ∧ C.IsSymm ∧
        ∀ U : Mat4 K, U.IsSymm →
          f U = c₀ + (G * U).trace + halfWeylForm M U + oppHalfWeylForm A U + ricciForm S U
            + (C * U.adjugate).trace + c₄ * U.det) →
      ∃ (c₀ c₄ : K) (G S C : Mat4 K) (M A : BinaryQuartic K),
        G.IsSymm ∧ S.IsSymm ∧ C.IsSymm ∧
        ∀ U : Mat4 K, U.IsSymm →
          α * f U = c₀ + (G * U).trace + halfWeylForm M U + oppHalfWeylForm A U + ricciForm S U
            + (C * U.adjugate).trace + c₄ * U.det := by
    rintro f α ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, hf⟩
    refine ⟨α * c₀, α * c₄, α • G, α • S, α • C, α • M, α • A,
      hG.smul α, hS.smul α, hC.smul α, fun U hU ↦ ?_⟩
    rw [hf U hU]
    have hw : halfWeylForm (α • M) U = α * halfWeylForm M U := by
      simp only [halfWeylForm, Pi.smul_apply, smul_eq_mul]; ring
    have hwt : oppHalfWeylForm (α • A) U = α * oppHalfWeylForm A U := by
      simp only [oppHalfWeylForm_expand, Pi.smul_apply, smul_eq_mul]; ring
    have hr : ricciForm (α • S) U = α * ricciForm S U := by
      simp only [ricciForm, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
    rw [hw, hwt, hr, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  have hzero : ∃ (c₀ c₄ : K) (G S C : Mat4 K) (M A : BinaryQuartic K),
      G.IsSymm ∧ S.IsSymm ∧ C.IsSymm ∧
      ∀ U : Mat4 K, U.IsSymm →
        (0 : K) = c₀ + (G * U).trace + halfWeylForm M U + oppHalfWeylForm A U + ricciForm S U
          + (C * U.adjugate).trace + c₄ * U.det :=
    ⟨0, 0, 0, 0, 0, 0, 0, isSymm_zero, isSymm_zero, isSymm_zero, fun U _ ↦ by
      simp [halfWeylForm, oppHalfWeylForm, ricciForm]⟩
  by_cases hinj : Function.Injective r
  · let σ : Equiv.Perm (Fin 4) := Tuple.sort r
    have hmono : StrictMono (r ∘ σ) := fun a b hab ↦
      lt_of_le_of_ne (Tuple.monotone_sort r hab.le) fun h ↦ hab.ne (σ.injective (hinj h))
    have hperm : ∀ L : Frame4 K,
        frameMinor r L = (Equiv.Perm.sign σ : K) * frameMinor (r ∘ σ) L := fun L ↦ by
      have hsub : L.submatrix (fun i ↦ rowIdx (r (σ i))) id =
          (L.submatrix (fun i ↦ rowIdx (r i)) id).submatrix σ id := rfl
      have hdet := Matrix.det_permute σ (L.submatrix (fun i ↦ rowIdx (r i)) id)
      have hsign : (Equiv.Perm.sign σ : K) * (Equiv.Perm.sign σ : K) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      have hdet' : frameMinor (r ∘ σ) L = (Equiv.Perm.sign σ : K) * frameMinor r L := by
        simpa only [frameMinor, Function.comp_apply, hsub] using hdet
      rw [hdet', ← mul_assoc, hsign, one_mul]
    suffices hstrict : ∀ (r' : Fin 4 → Fin 8), StrictMono r' →
        ∃ (c₀ c₄ : K) (G S C : Mat4 K) (M A : BinaryQuartic K),
          G.IsSymm ∧ S.IsSymm ∧ C.IsSymm ∧
          ∀ U : Mat4 K, U.IsSymm →
            frameMinor r' (graphFrame U) =
              c₀ + (G * U).trace + halfWeylForm M U + oppHalfWeylForm A U + ricciForm S U
                + (C * U.adjugate).trace + c₄ * U.det by
      obtain ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, h⟩ :=
        hscale (Equiv.Perm.sign σ : K) (hstrict (r ∘ σ) hmono)
      exact ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, fun U hU ↦ by rw [hperm]; exact h U hU⟩
    intro r' hr'
    have hdeg1 : ∀ (a b : Fin 4),
        ∃ (c₀ c₄ : K) (G S C : Mat4 K) (M A : BinaryQuartic K),
          G.IsSymm ∧ S.IsSymm ∧ C.IsSymm ∧
          ∀ U : Mat4 K, U.IsSymm →
            U a b = c₀ + (G * U).trace + halfWeylForm M U + oppHalfWeylForm A U + ricciForm S U
              + (C * U.adjugate).trace + c₄ * U.det := fun a b ↦
      ⟨0, 0, symBasis a b, 0, 0, 0, 0, symBasis_isSymm a b, isSymm_zero, isSymm_zero,
        fun U hU ↦ by
          have htr : (symBasis a b * U).trace = U a b := by
            rw [Matrix.trace_mul_comm, trace_symBasis hU a b]
          simp [halfWeylForm, oppHalfWeylForm, ricciForm, htr]⟩
    have hdeg2 : ∀ (a b c d : Fin 4),
        ∃ (c₀ c₄ : K) (G S C : Mat4 K) (M A : BinaryQuartic K),
          G.IsSymm ∧ S.IsSymm ∧ C.IsSymm ∧
          ∀ U : Mat4 K, U.IsSymm →
            minor2 U a b c d = c₀ + (G * U).trace + halfWeylForm M U + oppHalfWeylForm A U +
              ricciForm S U + (C * U.adjugate).trace + c₄ * U.det := fun a b c d ↦ by
      obtain ⟨M, A, S, hS, h⟩ := minor2_decomp (K := K) a b c d
      exact ⟨0, 0, 0, S, 0, M, A, isSymm_zero, hS, isSymm_zero, fun U hU ↦ by
        simp [h U hU]⟩
    have hdeg3 : ∀ (a b : Fin 4),
        ∃ (c₀ c₄ : K) (G S C : Mat4 K) (M A : BinaryQuartic K),
          G.IsSymm ∧ S.IsSymm ∧ C.IsSymm ∧
          ∀ U : Mat4 K, U.IsSymm →
            U.adjugate a b = c₀ + (G * U).trace + halfWeylForm M U + oppHalfWeylForm A U +
              ricciForm S U + (C * U.adjugate).trace + c₄ * U.det := fun a b ↦
      ⟨0, 0, 0, 0, symBasis a b, 0, 0, isSymm_zero, isSymm_zero, symBasis_isSymm a b,
        fun U hU ↦ by
          have hUsymAdj : U.adjugate.IsSymm := by
            show U.adjugate.transpose = U.adjugate
            rw [Matrix.adjugate_transpose, hU.eq]
          have htr : (symBasis a b * U.adjugate).trace = U.adjugate a b := by
            rw [Matrix.trace_mul_comm, trace_symBasis hUsymAdj a b]
          simp [halfWeylForm, oppHalfWeylForm, ricciForm, htr]⟩
    by_cases h3 : (r' 3).val < 4
    · have hr0 : r' 0 = 0 := by have := hr' (by decide : (0 : Fin 4) < 1); have := hr' (by decide : (1 : Fin 4) < 2); have := hr' (by decide : (2 : Fin 4) < 3); ext; omega
      have hr1 : r' 1 = 1 := by have := hr' (by decide : (0 : Fin 4) < 1); have := hr' (by decide : (1 : Fin 4) < 2); have := hr' (by decide : (2 : Fin 4) < 3); ext; omega
      have hr2 : r' 2 = 2 := by have := hr' (by decide : (0 : Fin 4) < 1); have := hr' (by decide : (1 : Fin 4) < 2); have := hr' (by decide : (2 : Fin 4) < 3); ext; omega
      have hr3 : r' 3 = 3 := by have := hr' (by decide : (0 : Fin 4) < 1); have := hr' (by decide : (1 : Fin 4) < 2); have := hr' (by decide : (2 : Fin 4) < 3); ext; omega
      refine ⟨1, 0, 0, 0, 0, 0, 0, isSymm_zero, isSymm_zero, isSymm_zero, fun U _ ↦ ?_⟩
      simp [frameMinor, graphFrame, rowIdx, hr0, hr1, hr2, hr3, det_fin_four,
        halfWeylForm, oppHalfWeylForm, ricciForm]
    · by_cases h2 : (r' 2).val < 4
      · have h01 := hr' (by decide : (0 : Fin 4) < 1)
        have h12 := hr' (by decide : (1 : Fin 4) < 2)
        have hfin : (r' 0 = 0 ∧ r' 1 = 1 ∧ r' 2 = 2) ∨ (r' 0 = 0 ∧ r' 1 = 1 ∧ r' 2 = 3) ∨
            (r' 0 = 0 ∧ r' 1 = 2 ∧ r' 2 = 3) ∨ (r' 0 = 1 ∧ r' 1 = 2 ∧ r' 2 = 3) := by
          have : (r' 0).val < (r' 1).val := h01
          have : (r' 1).val < (r' 2).val := h12
          omega
        obtain ⟨b, h3eq⟩ : ∃ b : Fin 4, r' 3 = ⟨b.val + 4, by omega⟩ :=
          ⟨⟨(r' 3).val - 4, by omega⟩, by ext; simp; omega⟩
        rcases hfin with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
        · obtain ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, h⟩ := hdeg1 b 3
          exact ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, fun U hU ↦ by
            rw [← h U hU]; fin_cases b <;>
              simp [frameMinor, graphFrame, rowIdx, e0, e1, e2, h3eq, det_fin_four]⟩
        · obtain ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, h⟩ := hscale (-1) (hdeg1 b 2)
          exact ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, fun U hU ↦ by
            rw [← h U hU]; fin_cases b <;>
              simp [frameMinor, graphFrame, rowIdx, e0, e1, e2, h3eq, det_fin_four]⟩
        · obtain ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, h⟩ := hdeg1 b 1
          exact ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, fun U hU ↦ by
            rw [← h U hU]; fin_cases b <;>
              simp [frameMinor, graphFrame, rowIdx, e0, e1, e2, h3eq, det_fin_four]⟩
        · obtain ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, h⟩ := hscale (-1) (hdeg1 b 0)
          exact ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, fun U hU ↦ by
            rw [← h U hU]; fin_cases b <;>
              simp [frameMinor, graphFrame, rowIdx, e0, e1, e2, h3eq, det_fin_four]⟩
      · by_cases h1 : (r' 1).val < 4
        · let a : Fin 4 := ⟨(r' 2).val - 4, by omega⟩
          let b : Fin 4 := ⟨(r' 3).val - 4, by omega⟩
          have h01 := hr' (by decide : (0 : Fin 4) < 1)
          have hfin : (r' 0 = 0 ∧ r' 1 = 1) ∨ (r' 0 = 0 ∧ r' 1 = 2) ∨ (r' 0 = 0 ∧ r' 1 = 3) ∨
              (r' 0 = 1 ∧ r' 1 = 2) ∨ (r' 0 = 1 ∧ r' 1 = 3) ∨ (r' 0 = 2 ∧ r' 1 = 3) := by
            have : (r' 0).val < (r' 1).val := h01
            omega
          have h2eq : r' 2 = ⟨a.val + 4, by omega⟩ := by ext; simp [a]; omega
          have h3eq : r' 3 = ⟨b.val + 4, by omega⟩ := by ext; simp [b]; omega
          rcases hfin with ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩
          · obtain ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, h⟩ := hdeg2 a b 2 3
            exact ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, fun U hU ↦ by
              rw [← h U hU]; simp [frameMinor, graphFrame, rowIdx, e0, e1, h2eq, h3eq,
                det_fin_four, minor2]⟩
          · obtain ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, h⟩ := hscale (-1) (hdeg2 a b 1 3)
            exact ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, fun U hU ↦ by
              rw [← h U hU]; simp [frameMinor, graphFrame, rowIdx, e0, e1, h2eq, h3eq,
                det_fin_four, minor2]⟩
          · obtain ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, h⟩ := hdeg2 a b 1 2
            exact ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, fun U hU ↦ by
              rw [← h U hU]; simp [frameMinor, graphFrame, rowIdx, e0, e1, h2eq, h3eq,
                det_fin_four, minor2]⟩
          · obtain ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, h⟩ := hdeg2 a b 0 3
            exact ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, fun U hU ↦ by
              rw [← h U hU]; simp [frameMinor, graphFrame, rowIdx, e0, e1, h2eq, h3eq,
                det_fin_four, minor2]⟩
          · obtain ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, h⟩ := hscale (-1) (hdeg2 a b 0 2)
            exact ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, fun U hU ↦ by
              rw [← h U hU]; simp [frameMinor, graphFrame, rowIdx, e0, e1, h2eq, h3eq,
                det_fin_four, minor2]⟩
          · obtain ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, h⟩ := hdeg2 a b 0 1
            exact ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, fun U hU ↦ by
              rw [← h U hU]; simp [frameMinor, graphFrame, rowIdx, e0, e1, h2eq, h3eq,
                det_fin_four, minor2]⟩
        · by_cases h0 : (r' 0).val < 4
          · obtain ⟨a, h0eq⟩ : ∃ a : Fin 4, r' 0 = ⟨a.val, by omega⟩ :=
              ⟨⟨(r' 0).val, h0⟩, by ext; simp⟩
            have h12 := hr' (by decide : (1 : Fin 4) < 2)
            have h23 := hr' (by decide : (2 : Fin 4) < 3)
            have hfin : (r' 1 = 4 ∧ r' 2 = 5 ∧ r' 3 = 6) ∨ (r' 1 = 4 ∧ r' 2 = 5 ∧ r' 3 = 7) ∨
                (r' 1 = 4 ∧ r' 2 = 6 ∧ r' 3 = 7) ∨ (r' 1 = 5 ∧ r' 2 = 6 ∧ r' 3 = 7) := by
              have : (r' 1).val < (r' 2).val := h12
              have : (r' 2).val < (r' 3).val := h23
              omega
            rcases hfin with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
            · obtain ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, h⟩ := hscale (-1) (hdeg3 a 3)
              refine ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, fun U hU ↦ ?_⟩
              rw [← h U hU]
              fin_cases a <;>
                simp [frameMinor, graphFrame, rowIdx, h0eq, e1, e2, e3, det_fin_four,
                  Matrix.adjugate_apply, Matrix.updateRow_apply] <;> ring
            · obtain ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, h⟩ := hdeg3 a 2
              refine ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, fun U hU ↦ ?_⟩
              rw [← h U hU]
              fin_cases a <;>
                simp [frameMinor, graphFrame, rowIdx, h0eq, e1, e2, e3, det_fin_four,
                  Matrix.adjugate_apply, Matrix.updateRow_apply] <;> ring
            · obtain ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, h⟩ := hscale (-1) (hdeg3 a 1)
              refine ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, fun U hU ↦ ?_⟩
              rw [← h U hU]
              fin_cases a <;>
                simp [frameMinor, graphFrame, rowIdx, h0eq, e1, e2, e3, det_fin_four,
                  Matrix.adjugate_apply, Matrix.updateRow_apply] <;> ring
            · obtain ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, h⟩ := hdeg3 a 0
              refine ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, fun U hU ↦ ?_⟩
              rw [← h U hU]
              fin_cases a <;>
                simp [frameMinor, graphFrame, rowIdx, h0eq, e1, e2, e3, det_fin_four,
                  Matrix.adjugate_apply, Matrix.updateRow_apply]
          · have hr0 : r' 0 = 4 := by have := hr' (by decide : (0 : Fin 4) < 1); have := hr' (by decide : (1 : Fin 4) < 2); have := hr' (by decide : (2 : Fin 4) < 3); ext; omega
            have hr1 : r' 1 = 5 := by have := hr' (by decide : (0 : Fin 4) < 1); have := hr' (by decide : (1 : Fin 4) < 2); have := hr' (by decide : (2 : Fin 4) < 3); ext; omega
            have hr2 : r' 2 = 6 := by have := hr' (by decide : (0 : Fin 4) < 1); have := hr' (by decide : (1 : Fin 4) < 2); have := hr' (by decide : (2 : Fin 4) < 3); ext; omega
            have hr3 : r' 3 = 7 := by have := hr' (by decide : (0 : Fin 4) < 1); have := hr' (by decide : (1 : Fin 4) < 2); have := hr' (by decide : (2 : Fin 4) < 3); ext; omega
            refine ⟨0, 1, 0, 0, 0, 0, 0, isSymm_zero, isSymm_zero, isSymm_zero, fun U _ ↦ ?_⟩
            have hsub : (graphFrame U).submatrix (fun i ↦ rowIdx (r' i)) id = U := by
              ext i j; fin_cases i <;> simp [graphFrame, rowIdx, hr0, hr1, hr2, hr3]
            simp [frameMinor, hsub, halfWeylForm, oppHalfWeylForm, ricciForm]
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j : Fin 4, r i = r j ∧ i ≠ j := by
      by_contra h; push Not at h; exact hinj fun i j hij ↦ h i j hij
    obtain ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, hz⟩ := hzero
    refine ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, fun U hU ↦ ?_⟩
    rw [← hz U hU]
    exact Matrix.det_zero_of_row_eq hne (by ext k; simp [hij])

/-- **Lemma 2.1(i):** Every Plücker form `F` restricts on symmetric `4 × 4` matrices to
`c₀ + tr(G U) + W_M(U) + W̃_A(U) + R_S(U) + tr(C adj U) + c₄ det U`. -/
theorem IsPluckerForm.affine_decomp {F : Frame4 K → K} (hF : IsPluckerForm F) :
    ∃ (c₀ c₄ : K) (G S C : Mat4 K) (M A : BinaryQuartic K),
      G.IsSymm ∧ S.IsSymm ∧ C.IsSymm ∧
      ∀ U : Mat4 K, U.IsSymm →
        F (graphFrame U) =
          c₀ + (G * U).trace + halfWeylForm M U + oppHalfWeylForm A U + ricciForm S U
            + (C * U.adjugate).trace + c₄ * U.det := by
  rcases hF with ⟨terms, hterms⟩
  induction terms generalizing F with
  | nil =>
    exact ⟨0, 0, 0, 0, 0, 0, 0, isSymm_zero, isSymm_zero, isSymm_zero, fun U _ ↦ by
      simp [hterms, halfWeylForm, oppHalfWeylForm, ricciForm]⟩
  | cons t ts ih =>
    obtain ⟨a₀, a₄, G₁, S₁, C₁, M₁, A₁, hG₁, hS₁, hC₁, ha⟩ := frameMinor_affine_decomp (K := K) t.2
    obtain ⟨b₀, b₄, G₂, S₂, C₂, M₂, A₂, hG₂, hS₂, hC₂, hb⟩ :=
      ih (F := fun L ↦ (ts.map fun u ↦ u.1 * frameMinor u.2 L).sum) (fun _ ↦ rfl)
    refine ⟨t.1 * a₀ + b₀, t.1 * a₄ + b₄, t.1 • G₁ + G₂, t.1 • S₁ + S₂, t.1 • C₁ + C₂,
      t.1 • M₁ + M₂, t.1 • A₁ + A₂, (hG₁.smul _).add hG₂, (hS₁.smul _).add hS₂,
      (hC₁.smul _).add hC₂, fun U hU ↦ ?_⟩
    rw [hterms, List.map_cons, List.sum_cons, ha U hU, hb U hU]
    have hw : halfWeylForm (t.1 • M₁ + M₂) U = t.1 * halfWeylForm M₁ U + halfWeylForm M₂ U := by
      simp only [halfWeylForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hwt : oppHalfWeylForm (t.1 • A₁ + A₂) U =
        t.1 * oppHalfWeylForm A₁ U + oppHalfWeylForm A₂ U := by
      simp only [oppHalfWeylForm_expand, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hr : ricciForm (t.1 • S₁ + S₂) U = t.1 * ricciForm S₁ U + ricciForm S₂ U := by
      simp only [ricciForm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring
    rw [hw, hwt, hr, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
    ring

end AffineDecomp

/-! ## Existence of a spinor frame over an algebraically closed field -/

section SpinorFrame

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

omit [CharZero K] in
/-- Every element of an algebraically closed field has a square root. -/
theorem exists_sq_eq (a : K) : ∃ r : K, r ^ 2 = a := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C a : Polynomial K).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num : (0 : ℕ) < 2)]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
  exact ⟨r, by simpa [sub_eq_zero] using hr⟩

/-- Over an algebraically closed field of characteristic 0, every nondegenerate symmetric
`n × n` matrix is congruent to the identity matrix `1`. -/
theorem exists_congr_eq_one {n : ℕ} (G : Matrix (Fin n) (Fin n) K) (hG : G.IsSymm)
    (hdet : G.det ≠ 0) :
    ∃ P : Matrix (Fin n) (Fin n) K, IsUnit P.det ∧ P.transpose * G * P = 1 := by
  induction n with
  | zero =>
    exact ⟨1, by simp, by ext i; exact Fin.elim0 i⟩
  | succ m ih =>
    have hGne : G ≠ 0 := fun h ↦ hdet (by rw [h, Matrix.det_zero])
    have hex_v : ∃ v : Fin (m + 1) → K, ∑ i, ∑ j, v i * G i j * v j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hGne; ext i j
      let ei : Fin (m + 1) → K := Pi.single i 1
      let ej : Fin (m + 1) → K := Pi.single j 1
      have hii := hall ei
      have hjj := hall ej
      have hij := hall (ei + ej)
      have hGji : G j i = G i j := congrFun (congrFun hG i) j
      simp only [ei, ej, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hii hjj
      have hexp : ∑ a, ∑ b, (ei + ej) a * G a b * (ei + ej) b =
          G i i + G i j + G j i + G j j := by
        simp only [Pi.add_apply, ei, ej, add_mul, mul_add, Finset.sum_add_distrib,
          Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      rw [hexp, hii, hjj, hGji] at hij
      have h2 : (2 : K) * G i j = 0 := by linear_combination hij
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    obtain ⟨v, hv⟩ := hex_v
    obtain ⟨r, hr⟩ := exists_sq_eq (∑ i, ∑ j, v i * G i j * v j)
    let v₀ : Fin (m + 1) → K := r⁻¹ • v
    have hv0 : ∑ i, ∑ j, v₀ i * G i j * v₀ j = 1 := by
      have : ∑ i, ∑ j, v₀ i * G i j * v₀ j = (r ^ 2)⁻¹ * ∑ i, ∑ j, v i * G i j * v j := by
        simp only [v₀, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [this, hr, inv_mul_cancel₀ hv]
    have hv0ne : v₀ ≠ 0 := fun h ↦ by
      simp [h] at hv0
    obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), v₀ k ≠ 0 := Function.ne_iff.mp hv0ne
    let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      Matrix.of fun i j ↦
        if hj : j = 0 then v₀ i
        else if i = k.succAbove ⟨j.val - 1, by omega⟩ then 1 else 0
    have hQdet : IsUnit Q.det := by
      apply isUnit_det_of_injective_mulVec
      intro x y hxy
      have h0 : Q.mulVec (x - y) = 0 := by
        rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hxy
      set u := x - y
      have hu0 : u 0 = 0 := by
        have hkk := congrFun h0 k
        have hsum : Q.mulVec u k = v₀ k * u 0 := by
          simp only [Matrix.mulVec, dotProduct, Q, Matrix.of_apply]
          rw [Fin.sum_univ_succ]
          have hrest : ∀ j : Fin m,
              (if h : j.succ = 0 then v₀ k else if k = k.succAbove ⟨j.succ.val - 1, by omega⟩
                then 1 else 0) * u j.succ = 0 := fun j ↦ by
            have hne : j.succ ≠ 0 := Fin.succ_ne_zero j
            simp [hne]
          simp_rw [hrest]
          simp
        rw [hsum] at hkk
        exact (mul_eq_zero.mp hkk).resolve_left hk
      have hui : ∀ j : Fin m, u j.succ = 0 := fun j ↦ by
        have hkj := congrFun h0 (k.succAbove j)
        have hsum : Q.mulVec u (k.succAbove j) = u j.succ := by
          simp only [Matrix.mulVec, dotProduct, Q, Matrix.of_apply]
          rw [Fin.sum_univ_succ]
          simp only [dite_true, hu0, mul_zero, zero_add]
          have hterm : ∀ l : Fin m,
              (if h : l.succ = 0 then v₀ (k.succAbove j)
                else if k.succAbove j = k.succAbove ⟨l.succ.val - 1, by omega⟩ then 1 else 0) *
                u l.succ = if l = j then u l.succ else 0 := fun l ↦ by
            have hne : l.succ ≠ 0 := Fin.succ_ne_zero l
            have hidx : (⟨l.succ.val - 1, by omega⟩ : Fin m) = l := by ext; simp
            simp only [hne, dite_false, hidx]
            by_cases hlj : l = j
            · subst hlj; simp
            · have : k.succAbove j ≠ k.succAbove l := fun h ↦ hlj (Fin.succAbove_right_injective h).symm
              simp [this, hlj]
          simp_rw [hterm]
          simp
        rw [hsum] at hkj; exact hkj
      have hu : u = 0 := by ext j; refine Fin.cases hu0 hui j
      exact sub_eq_zero.mp hu
    let G₁ := Q.transpose * G * Q
    have hG₁sym : G₁.IsSymm := by
      simp [G₁, Matrix.IsSymm, Matrix.transpose_mul, hG.eq, Matrix.mul_assoc]
    have hG₁00 : G₁ 0 0 = 1 := by
      have : G₁ 0 0 = ∑ i, ∑ j, v₀ i * G i j * v₀ j := by
        simp only [G₁, Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply, dite_true,
          Finset.mul_sum, mul_assoc]
      rw [this, hv0]
    let E : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      Matrix.of fun i j ↦
        if i = 0 then if j = 0 then 1 else -G₁ 0 j
        else if i = j then 1 else 0
    have hEdet : IsUnit E.det := by
      have htri : E.BlockTriangular id := fun i j hij ↦ by
        simp only [id_eq] at hij
        have h0 : i ≠ 0 := by intro h; subst h; exact absurd hij (Fin.not_lt_zero j)
        have hne : i ≠ j := ne_of_gt hij
        simp [E, h0, hne]
      rw [Matrix.det_of_isUpperTriangular htri]
      have hprod : ∏ i : Fin (m + 1), E i i = 1 := by
        refine Finset.prod_eq_one fun i _ ↦ ?_
        by_cases hi : i = 0 <;> simp [E, hi]
      rw [hprod]; exact isUnit_one
    let G₂ := E.transpose * G₁ * E
    have hG₂sym : G₂.IsSymm := by
      simp [G₂, Matrix.IsSymm, Matrix.transpose_mul, hG₁sym.eq, Matrix.mul_assoc]
    have hE0 : ∀ i : Fin (m + 1), E i 0 = if i = 0 then 1 else 0 := fun i ↦ by
      by_cases hi : i = 0 <;> simp [E, hi]
    have hG₂00 : G₂ 0 0 = 1 := by
      simp [G₂, Matrix.mul_apply, Matrix.transpose_apply, hE0, hG₁00]
    have hG₂0j : ∀ j : Fin m, G₂ 0 j.succ = 0 := fun j ↦ by
      have hEj : ∀ i : Fin (m + 1), E i j.succ =
          if i = 0 then -G₁ 0 j.succ else if i = j.succ then 1 else 0 := fun i ↦ by
        have hne : j.succ ≠ 0 := Fin.succ_ne_zero j
        by_cases hi : i = 0 <;> simp [E, hi, hne]
      have hrow0 : ∀ y : Fin (m + 1), (E.transpose * G₁) 0 y = G₁ 0 y := fun y ↦ by
        simp [Matrix.mul_apply, Matrix.transpose_apply, hE0]
      change ∑ y : Fin (m + 1), (E.transpose * G₁) 0 y * E y j.succ = 0
      simp_rw [hrow0, hEj]
      rw [Fin.sum_univ_succ]
      simp only [ite_true, hG₁00, mul_neg]
      have hrest : ∑ x : Fin m, G₁ 0 x.succ * (if x.succ = 0 then -G₁ 0 j.succ
          else if x.succ = j.succ then 1 else 0) = G₁ 0 j.succ := by
        have : ∀ x : Fin m, G₁ 0 x.succ * (if x.succ = 0 then -G₁ 0 j.succ
            else if x.succ = j.succ then 1 else 0) = if x = j then G₁ 0 j.succ else 0 := fun x ↦ by
          simp only [Fin.succ_ne_zero, ite_false]
          by_cases hxj : x = j
          · subst hxj; simp
          · simp [hxj, Fin.succ_inj]
        simp_rw [this]
        simp
      rw [hrest]; ring
    have hG₂j0 : ∀ j : Fin m, G₂ j.succ 0 = 0 := fun j ↦ by
      have h := congrFun (congrFun hG₂sym j.succ) 0
      rw [Matrix.transpose_apply] at h
      rw [← h, hG₂0j j]
    let H : Matrix (Fin m) (Fin m) K := G₂.submatrix Fin.succ Fin.succ
    have hHsym : H.IsSymm := by
      ext i j; exact congrFun (congrFun hG₂sym i.succ) j.succ
    have hG₂det : G₂.det ≠ 0 := by
      simp only [G₂, G₁, Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero (mul_ne_zero hEdet.ne_zero
        (mul_ne_zero (mul_ne_zero hQdet.ne_zero hdet) hQdet.ne_zero)) hEdet.ne_zero
    have hHdet : H.det ≠ 0 := by
      have hG₂eq : G₂.det = H.det := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, one_mul, hG₂00, hG₂0j, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero]
        rfl
      rwa [← hG₂eq]
    obtain ⟨P', hP'det, hP'eq⟩ := ih H hHsym hHdet
    let Pblock : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      Matrix.of fun i j ↦
        Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ P' i' j') j) i
    have hPb00 : Pblock 0 0 = 1 := rfl
    have hPb0s : ∀ j' : Fin m, Pblock 0 j'.succ = 0 := fun _ ↦ rfl
    have hPbs0 : ∀ i' : Fin m, Pblock i'.succ 0 = 0 := fun _ ↦ rfl
    have hPbss : ∀ i' j' : Fin m, Pblock i'.succ j'.succ = P' i' j' := fun _ _ ↦ rfl
    have hPbdet : IsUnit Pblock.det := by
      have hdet_eq : Pblock.det = P'.det := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, one_mul, hPb00, hPb0s, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero]
        rfl
      rwa [hdet_eq]
    refine ⟨Q * E * Pblock, ?_, ?_⟩
    · simp only [Matrix.det_mul]
      exact (hQdet.mul hEdet).mul hPbdet
    · have hmul : (Q * E * Pblock).transpose * G * (Q * E * Pblock) =
          Pblock.transpose * G₂ * Pblock := by
        simp only [G₂, G₁, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hmul]
      ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
          hPb00, hPbs0, hG₂00]
      · simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
          hPb00, hPb0s, hPbs0, hG₂0j, Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
      · simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
          hPb00, hPb0s, hPbs0, hG₂j0, Matrix.one_apply_ne (Fin.succ_ne_zero i')]
      · have hentry : (Pblock.transpose * G₂ * Pblock) i'.succ j'.succ =
            (P'.transpose * H * P') i' j' := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
            hPb0s, hPbss, zero_mul, mul_zero, zero_add]
          rfl
        rw [hentry, hP'eq]
        simp [Matrix.one_apply, Fin.succ_inj]

/-- **Spinor frame existence:** Over `[Field K] [CharZero K] [IsAlgClosed K]`, every nondegenerate
symmetric `4 × 4` matrix `G` admits an invertible `A` with `Aᵀ G A = G₀`. -/
theorem exists_spinor_frame (G : Mat4 K) (hG : G.IsSymm) (hdet : G.det ≠ 0) :
    ∃ A : Mat4 K, IsUnit A.det ∧ A.transpose * G * A = G0 := by
  obtain ⟨P, hPdet, hPeq⟩ := exists_congr_eq_one G hG hdet
  obtain ⟨ι, hι⟩ := exists_sq_eq (-1 : K)
  let C₀ : Mat4 K :=
    !![1, 0, 0, 1 / 2;
       0, ι, ι / 2, 0;
       0, 1, -1 / 2, 0;
       ι, 0, 0, -ι / 2]
  have hC₀ : C₀.transpose * C₀ = G0 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [C₀, G0, Matrix.mul_apply, Fin.sum_univ_four]
    all_goals
      ring_nf
      simp only [hι]
      ring
  have hC₀det : IsUnit C₀.det := by
    have hd : C₀.det = -1 := by
      simp only [det_fin_four, C₀, Fin.isValue]
      norm_num
      linear_combination hι
    rw [hd]
    exact isUnit_one.neg
  refine ⟨P * C₀, ?_, ?_⟩
  · rw [Matrix.det_mul]; exact hPdet.mul hC₀det
  · calc (P * C₀).transpose * G * (P * C₀)
        = C₀.transpose * (P.transpose * G * P) * C₀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = C₀.transpose * C₀ := by rw [hPeq, Matrix.mul_one]
      _ = G0 := hC₀

end SpinorFrame

end Sma4D
