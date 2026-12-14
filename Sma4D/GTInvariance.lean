module

public import Sma4D.Defs
public import Sma4D.SymplecticCharts
import Sma4D.SpinorCalculus
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Chart-Independence and Symplectic Invariance of the Formal Gibbons–Tsarev Test

This module proves:
- Decomposition of the isotropy subgroup `Stab_{Sp(8)}(L₀)` into congruences and shears
  (`stab_baseFrame_decomp`).
- Exact scaling, congruence, and shear transformation laws for the 1-, 2-, and 3-jets of a
  Plücker form and for the cleared three-phase Gibbons–Tsarev polynomial `gtPoly`
  (Lemma 2.3(ii) and Lemma 3.4(iii) of the manuscript).
- Elimination of the Ricci/shear component `ricciForm S` by a shear `gShear (-S)`
  (`shear_kills_ricci`).
- Full `Sp(8, K)`-invariance of `IsNondegenPoint`, `PassesGTAt0`, and `IsGTIntegrable`.
- Unconditional GT-integrability criterion `isGTIntegrable_of_transitive`.
-/

namespace Sma4D

open Matrix

section Helpers

variable {K : Type*} [Field K]

/-- Every `affine_decomp` Plücker form has `deriv1/2/3` at `0` matching its graded components. -/
theorem affine_decomp_derivs [CharZero K] {F : Frame4 K → K}
    {c₀ c₄ : K} {G S C : Mat4 K} {M A : BinaryQuartic K}
    (hG : G.IsSymm)
    (hF : ∀ U : Mat4 K, U.IsSymm →
      F (graphFrame U) =
        c₀ + (G * U).trace + halfWeylForm M U + oppHalfWeylForm A U + ricciForm S U
          + (C * U.adjugate).trace + c₄ * U.det) :
    F baseFrame = c₀ ∧
    (∀ H : Mat4 K, H.IsSymm → deriv1 (affineEval F) 0 H = (G * H).trace) ∧
    symbolMat (affineEval F) 0 = G ∧
    (∀ H : Mat4 K, H.IsSymm →
      deriv2Diag (affineEval F) 0 H =
        2 * (halfWeylForm M H + oppHalfWeylForm A H + ricciForm S H)) ∧
    (∀ H : Mat4 K, H.IsSymm →
      deriv3Diag (affineEval F) 0 H = 6 * (C * H.adjugate).trace) := by
  have hpoly : ∀ (H : Mat4 K), H.IsSymm → ∀ t : K,
      affineEval F (0 + t • H) =
        c₀ + (G * H).trace * t
          + (halfWeylForm M H + oppHalfWeylForm A H + ricciForm S H) * t ^ 2
          + (C * H.adjugate).trace * t ^ 3 + (c₄ * H.det) * t ^ 4 := by
    intro H hH t
    simp only [affineEval, zero_add]
    rw [hF (t • H) (hH.smul t), Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      halfWeylForm_smul, oppHalfWeylForm_smul, ricciForm_smul, trace_adjugate_smul, det_smul_four]
    ring
  have h0 : F baseFrame = c₀ := by
    have := hF 0 isSymm_zero
    simpa [baseFrame, halfWeylForm, oppHalfWeylForm, ricciForm] using this
  have h1 : ∀ H : Mat4 K, H.IsSymm → deriv1 (affineEval F) 0 H = (G * H).trace := fun H hH ↦
    deriv1_eq_of_poly4 (hpoly H hH)
  have hsym : symbolMat (affineEval F) 0 = G := by
    ext i j
    simp only [symbolMat, Matrix.of_apply]
    rw [h1 (symBasis i j) (symBasis_isSymm i j), trace_symBasis hG i j]
  have h2 : ∀ H : Mat4 K, H.IsSymm →
      deriv2Diag (affineEval F) 0 H =
        2 * (halfWeylForm M H + oppHalfWeylForm A H + ricciForm S H) := fun H hH ↦
    deriv2Diag_eq_of_poly4 (hpoly H hH)
  have h3 : ∀ H : Mat4 K, H.IsSymm →
      deriv3Diag (affineEval F) 0 H = 6 * (C * H.adjugate).trace := fun H hH ↦
    deriv3Diag_eq_of_poly4 (hpoly H hH)
  exact ⟨h0, h1, hsym, h2, h3⟩

/-- Polarization of a quadratic functional `Q`. -/
def quadPolar (Q : Mat4 K → K) (A B : Mat4 K) : K := Q (A + B) - Q A - Q B

theorem quadPolar_halfWeyl_add_left (M : BinaryQuartic K) (A B C : Mat4 K) :
    quadPolar (halfWeylForm M) (A + B) C =
      quadPolar (halfWeylForm M) A C + quadPolar (halfWeylForm M) B C := by
  simp only [quadPolar, halfWeylForm, Matrix.add_apply]; ring

theorem quadPolar_halfWeyl_smul_left (M : BinaryQuartic K) (t : K) (A B : Mat4 K) :
    quadPolar (halfWeylForm M) (t • A) B = t * quadPolar (halfWeylForm M) A B := by
  simp only [quadPolar, halfWeylForm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem quadPolar_oppHalfWeyl_add_left (A' : BinaryQuartic K) (A B C : Mat4 K) :
    quadPolar (oppHalfWeylForm A') (A + B) C =
      quadPolar (oppHalfWeylForm A') A C + quadPolar (oppHalfWeylForm A') B C := by
  simp only [quadPolar, oppHalfWeylForm_expand, Matrix.add_apply]; ring

theorem quadPolar_oppHalfWeyl_smul_left (A' : BinaryQuartic K) (t : K) (A B : Mat4 K) :
    quadPolar (oppHalfWeylForm A') (t • A) B = t * quadPolar (oppHalfWeylForm A') A B := by
  simp only [quadPolar, oppHalfWeylForm_expand, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem quadPolar_ricci_eq (S A B : Mat4 K) :
    quadPolar (ricciForm S) A B =
      (G0 * A).trace * (S * B).trace + (G0 * B).trace * (S * A).trace
        - (G0 * A * S * B).trace - (G0 * B * S * A).trace := by
  simp only [quadPolar, ricciForm, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  ring

theorem quadPolar_ricci_add_left (S A B C : Mat4 K) :
    quadPolar (ricciForm S) (A + B) C =
      quadPolar (ricciForm S) A C + quadPolar (ricciForm S) B C := by
  simp only [quadPolar_ricci_eq, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  ring

theorem quadPolar_ricci_smul_left (S : Mat4 K) (t : K) (A B : Mat4 K) :
    quadPolar (ricciForm S) (t • A) B = t * quadPolar (ricciForm S) A B := by
  simp only [quadPolar_ricci_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem IsPluckerForm.deriv2_symm {F : Frame4 K → K} (A B : Mat4 K) :
    deriv2 (affineEval F) 0 A B = deriv2 (affineEval F) 0 B A := by
  simp only [deriv2, add_comm A B]
  ring

theorem IsPluckerForm.deriv2_add_left [CharZero K] {F : Frame4 K → K} (hF : IsPluckerForm F)
    {A B C : Mat4 K} (hA : A.IsSymm) (hB : B.IsSymm) (hC : C.IsSymm) :
    deriv2 (affineEval F) 0 (A + B) C =
      deriv2 (affineEval F) 0 A C + deriv2 (affineEval F) 0 B C := by
  obtain ⟨c₀, c₄, G, S, C', M, A', hG, hS, hC', hdecomp⟩ := hF.affine_decomp
  have ⟨_, _, _, h2, _⟩ := affine_decomp_derivs hG hdecomp
  have hpol : ∀ X Y : Mat4 K, X.IsSymm → Y.IsSymm →
      deriv2 (affineEval F) 0 X Y =
        quadPolar (halfWeylForm M) X Y + quadPolar (oppHalfWeylForm A') X Y
          + quadPolar (ricciForm S) X Y := fun X Y hX hY ↦ by
    simp only [deriv2, quadPolar]
    rw [h2 (X + Y) (hX.add hY), h2 X hX, h2 Y hY]
    ring
  rw [hpol (A + B) C (hA.add hB) hC, hpol A C hA hC, hpol B C hB hC,
    quadPolar_halfWeyl_add_left, quadPolar_oppHalfWeyl_add_left, quadPolar_ricci_add_left]
  ring

theorem IsPluckerForm.deriv2_smul_left [CharZero K] {F : Frame4 K → K} (hF : IsPluckerForm F)
    (t : K) {A B : Mat4 K} (hA : A.IsSymm) (hB : B.IsSymm) :
    deriv2 (affineEval F) 0 (t • A) B = t * deriv2 (affineEval F) 0 A B := by
  obtain ⟨c₀, c₄, G, S, C', M, A', hG, hS, hC', hdecomp⟩ := hF.affine_decomp
  have ⟨_, _, _, h2, _⟩ := affine_decomp_derivs hG hdecomp
  have hpol : ∀ X Y : Mat4 K, X.IsSymm → Y.IsSymm →
      deriv2 (affineEval F) 0 X Y =
        quadPolar (halfWeylForm M) X Y + quadPolar (oppHalfWeylForm A') X Y
          + quadPolar (ricciForm S) X Y := fun X Y hX hY ↦ by
    simp only [deriv2, quadPolar]
    rw [h2 (X + Y) (hX.add hY), h2 X hX, h2 Y hY]
    ring
  rw [hpol (t • A) B (hA.smul t) hB, hpol A B hA hB,
    quadPolar_halfWeyl_smul_left, quadPolar_oppHalfWeyl_smul_left, quadPolar_ricci_smul_left]
  ring

theorem IsPluckerForm.deriv2_add_right [CharZero K] {F : Frame4 K → K} (hF : IsPluckerForm F)
    {A B C : Mat4 K} (hA : A.IsSymm) (hB : B.IsSymm) (hC : C.IsSymm) :
    deriv2 (affineEval F) 0 A (B + C) =
      deriv2 (affineEval F) 0 A B + deriv2 (affineEval F) 0 A C := by
  rw [IsPluckerForm.deriv2_symm (F := F) A (B + C), hF.deriv2_add_left hB hC hA,
    IsPluckerForm.deriv2_symm (F := F) B A, IsPluckerForm.deriv2_symm (F := F) C A]

theorem IsPluckerForm.deriv2_smul_right [CharZero K] {F : Frame4 K → K} (hF : IsPluckerForm F)
    (t : K) {A B : Mat4 K} (hA : A.IsSymm) (hB : B.IsSymm) :
    deriv2 (affineEval F) 0 A (t • B) = t * deriv2 (affineEval F) 0 A B := by
  rw [IsPluckerForm.deriv2_symm (F := F) A (t • B), hF.deriv2_smul_left t hB hA,
    IsPluckerForm.deriv2_symm (F := F) B A]

theorem IsPluckerForm.deriv2_sub_left [CharZero K] {F : Frame4 K → K} (hF : IsPluckerForm F)
    {A B C : Mat4 K} (hA : A.IsSymm) (hB : B.IsSymm) (hC : C.IsSymm) :
    deriv2 (affineEval F) 0 (A - B) C =
      deriv2 (affineEval F) 0 A C - deriv2 (affineEval F) 0 B C := by
  rw [sub_eq_add_neg, ← neg_one_smul K B, hF.deriv2_add_left hA (hB.smul _) hC,
    hF.deriv2_smul_left (-1) hB hC]
  ring

theorem IsPluckerForm.deriv2_self [CharZero K] {F : Frame4 K → K} (hF : IsPluckerForm F)
    {A : Mat4 K} (hA : A.IsSymm) :
    deriv2 (affineEval F) 0 A A = deriv2Diag (affineEval F) 0 A := by
  obtain ⟨c₀, c₄, G, S, C', M, A', hG, hS, hC', hdecomp⟩ := hF.affine_decomp
  have ⟨_, _, _, h2, _⟩ := affine_decomp_derivs hG hdecomp
  simp only [deriv2]
  rw [show A + A = (2 : K) • A by rw [two_smul], h2 ((2 : K) • A) (hA.smul 2), h2 A hA,
    halfWeylForm_smul, oppHalfWeylForm_smul, ricciForm_smul]
  ring

/-- Rank-1 outer product `x yᵀ`. -/
def outer4 (x y : Vec4 K) : Mat4 K := Matrix.of fun i j ↦ x i * y j

theorem rankOne_eq_outer4 (x : Vec4 K) : rankOne x = outer4 x x := rfl

theorem symOuter_eq_outer4 (x y : Vec4 K) :
    symOuter x y = (1 / 2 : K) • (outer4 x y + outer4 y x) := by
  ext i j; simp [symOuter, outer4]

theorem trace_mul_outer4 (A : Mat4 K) (x y : Vec4 K) :
    (A * outer4 x y).trace = gDot A y x := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outer4, Matrix.of_apply, gDot]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem outer4_mul_mat_mul_outer4 (T : Mat4 K) (x y z w : Vec4 K) :
    outer4 x y * T * outer4 z w = gDot T y z • outer4 x w := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, outer4, Matrix.of_apply, gDot,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

theorem trace_rankOne_mul (A : Mat4 K) (x : Vec4 K) :
    (A * rankOne x).trace = gDot A x x := trace_mul_outer4 A x x

theorem trace_rankOne_mul_rankOne (G T : Mat4 K) (x y : Vec4 K) :
    (G * rankOne x * T * rankOne y).trace = gDot G y x * gDot T x y := by
  have hassoc : G * rankOne x * T * rankOne y = G * (outer4 x x * T * outer4 y y) := by
    simp only [rankOne_eq_outer4, Matrix.mul_assoc]
  rw [hassoc, outer4_mul_mat_mul_outer4, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    trace_mul_outer4]
  ring

theorem trace_rankOne_triple (G T : Mat4 K) (x y z : Vec4 K) :
    (G * rankOne x * T * rankOne y * T * rankOne z).trace =
      gDot G z x * gDot T x y * gDot T y z := by
  have hassoc : G * rankOne x * T * rankOne y * T * rankOne z =
      G * ((outer4 x x * T * outer4 y y) * T * outer4 z z) := by
    simp only [rankOne_eq_outer4, Matrix.mul_assoc]
  rw [hassoc, outer4_mul_mat_mul_outer4, Matrix.smul_mul, Matrix.smul_mul,
    outer4_mul_mat_mul_outer4, smul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    trace_mul_outer4]
  ring

theorem trace_symOuter_mul [CharZero K] {A : Mat4 K} (hA : A.IsSymm) (x y : Vec4 K) :
    (A * symOuter x y).trace = gDot A x y := by
  rw [symOuter_eq_outer4, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
    smul_eq_mul, trace_mul_outer4, trace_mul_outer4, gDot_symm hA y x]
  ring

theorem trace_symOuter_mul_rankOne (G T : Mat4 K) (x y z : Vec4 K) :
    (G * symOuter x y * T * rankOne z).trace =
      (gDot G z x * gDot T y z + gDot G z y * gDot T x z) / 2 := by
  have hassoc : G * symOuter x y * T * rankOne z =
      (1 / 2 : K) • (G * (outer4 x y * T * outer4 z z) + G * (outer4 y x * T * outer4 z z)) := by
    rw [symOuter_eq_outer4, rankOne_eq_outer4]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [hassoc, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
    outer4_mul_mat_mul_outer4, outer4_mul_mat_mul_outer4,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, trace_mul_outer4, trace_mul_outer4]
  ring

theorem trace_rankOne_mul_symOuter (G T : Mat4 K) (x y z : Vec4 K) :
    (G * rankOne z * T * symOuter x y).trace =
      (gDot G x z * gDot T z y + gDot G y z * gDot T z x) / 2 := by
  have hassoc : G * rankOne z * T * symOuter x y =
      (1 / 2 : K) • (G * (outer4 z z * T * outer4 x y) + G * (outer4 z z * T * outer4 y x)) := by
    rw [symOuter_eq_outer4, rankOne_eq_outer4]
    simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_assoc]
  rw [hassoc, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
    outer4_mul_mat_mul_outer4, outer4_mul_mat_mul_outer4,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, trace_mul_outer4, trace_mul_outer4]
  ring

theorem rankOne_mul_symm_mul_rankOne [CharZero K] {T : Mat4 K} (hT : T.IsSymm) (x y : Vec4 K) :
    rankOne x * T * rankOne y + rankOne y * T * rankOne x =
      (2 * gDot T x y) • symOuter x y := by
  rw [rankOne_eq_outer4, rankOne_eq_outer4, outer4_mul_mat_mul_outer4, outer4_mul_mat_mul_outer4,
    gDot_symm hT y x, symOuter_eq_outer4, ← smul_add, smul_smul]
  congr 1; ring

theorem rankOne_mul_symm_mul_rankOne_self (T : Mat4 K) (x : Vec4 K) :
    rankOne x * T * rankOne x = gDot T x x • rankOne x :=
  outer4_mul_mat_mul_outer4 T x x x x

theorem rankOne_isSymm (x : Vec4 K) : (rankOne x).IsSymm := by
  ext i j; simp [rankOne, mul_comm]

theorem symOuter_isSymm [CharZero K] (x y : Vec4 K) : (symOuter x y).IsSymm := by
  ext i j; simp [symOuter]; ring

theorem rankOne_wVec [CharZero K] (G : Mat4 K) (x y z : Vec4 K) :
    rankOne (wVec G x y z) =
      (gDot G y z ^ 2) • rankOne x
        - (2 * gDot G x z * gDot G y z) • symOuter x y
        + (gDot G x z ^ 2) • rankOne y := by
  ext i j
  simp only [rankOne, symOuter, wVec, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply]
  ring

/-- For any Plücker form `F`, the quadratic part vanishes on every rank-1 matrix `rankOne x`. -/
theorem IsPluckerForm.deriv2Diag_rankOne [CharZero K] {F : Frame4 K → K} (hF : IsPluckerForm F)
    (x : Vec4 K) :
    deriv2Diag (affineEval F) 0 (rankOne x) = 0 := by
  obtain ⟨c₀, c₄, G, S, C, M, A, hG, hS, hC, hdecomp⟩ := hF.affine_decomp
  have ⟨_, _, _, h2, _⟩ := affine_decomp_derivs hG hdecomp
  rw [h2 (rankOne x) (rankOne_isSymm x), halfWeylForm_rankOne, oppHalfWeylForm_rankOne,
    ricciForm, trace_rankOne_mul, trace_rankOne_mul, trace_rankOne_mul_rankOne]
  ring

theorem IsPluckerForm.deriv2_rankOne_self [CharZero K] {F : Frame4 K → K} (hF : IsPluckerForm F)
    (x : Vec4 K) :
    deriv2 (affineEval F) 0 (rankOne x) (rankOne x) = 0 := by
  rw [hF.deriv2_self (rankOne_isSymm x), hF.deriv2Diag_rankOne x]

theorem IsPluckerForm.deriv2_wVec [CharZero K] {F : Frame4 K → K} (hF : IsPluckerForm F)
    (G : Mat4 K) (x y z : Vec4 K) :
    deriv2 (affineEval F) 0 (rankOne (wVec G x y z)) (rankOne z) =
      gDot G y z ^ 2 * deriv2 (affineEval F) 0 (rankOne x) (rankOne z)
        - 2 * gDot G x z * gDot G y z * deriv2 (affineEval F) 0 (symOuter x y) (rankOne z)
        + gDot G x z ^ 2 * deriv2 (affineEval F) 0 (rankOne y) (rankOne z) := by
  rw [rankOne_wVec, hF.deriv2_add_left (((rankOne_isSymm x).smul _).sub ((symOuter_isSymm x y).smul _))
      ((rankOne_isSymm y).smul _) (rankOne_isSymm z),
    hF.deriv2_sub_left ((rankOne_isSymm x).smul _) ((symOuter_isSymm x y).smul _) (rankOne_isSymm z),
    hF.deriv2_smul_left _ (rankOne_isSymm x) (rankOne_isSymm z),
    hF.deriv2_smul_left _ (symOuter_isSymm x y) (rankOne_isSymm z),
    hF.deriv2_smul_left _ (rankOne_isSymm y) (rankOne_isSymm z)]

end Helpers

/-! ## Decomposition of `Stab_{Sp(8)}(L₀)` -/

section StabBaseFrame

variable {K : Type*} [Field K]

/-- Every symplectic transformation fixing the base plane `L₀` factors as
`g = gCongr A hA * gShear S hS`. -/
theorem stab_baseFrame_decomp {g : symplecticGroup (Fin 4) K}
    (hg : Matrix.toRows₂ (g.val * baseFrame) = 0) :
    ∃ (A : Mat4 K) (hA : IsUnit A.det) (S : Mat4 K) (hS : S.IsSymm),
      g = gCongr A hA * gShear S hS := by
  let A := Matrix.toBlocks₁₁ g.val
  let B := Matrix.toBlocks₁₂ g.val
  let C := Matrix.toBlocks₂₁ g.val
  let D := Matrix.toBlocks₂₂ g.val
  have hC : C = 0 := by
    ext i j
    have h := congrFun (congrFun hg i) j
    have hmul : (g.val * (baseFrame : Frame4 K)) (Sum.inr i) j = C i j := by
      simp [baseFrame, graphFrame, C, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.one_apply]
    simpa [Matrix.toRows₂, hmul] using h
  have hg_eq : g.val = Matrix.fromBlocks A B 0 D := by
    rw [← hC]; exact (Matrix.fromBlocks_toBlocks g.val).symm
  have hsp : g.val.transpose * Matrix.J (Fin 4) K * g.val = Matrix.J (Fin 4) K :=
    SymplecticGroup.mem_iff'.mp g.prop
  rw [hg_eq] at hsp
  simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_one, Matrix.mul_neg] at hsp
  have h12 : -(A.transpose * D) = -1 := by
    ext i j
    have h := congrFun (congrFun hsp (Sum.inl i)) (Sum.inr j)
    simpa [Matrix.fromBlocks] using h
  have hAD : A.transpose * D = 1 := neg_injective h12
  have h22 : D.transpose * B - B.transpose * D = 0 := by
    ext i j
    have h := congrFun (congrFun hsp (Sum.inr i)) (Sum.inr j)
    simpa [Matrix.fromBlocks, sub_eq_add_neg, add_comm] using h
  have hDB : D.transpose * B = B.transpose * D := sub_eq_zero.mp h22
  have hA : IsUnit A.det := by
    have hd : A.det * D.det = 1 := by
      rw [← Matrix.det_transpose A, ← Matrix.det_mul, hAD, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hd)
  have hD : D = A⁻¹.transpose := by
    have h1 : A⁻¹.transpose * (A.transpose * D) = A⁻¹.transpose := by rw [hAD, Matrix.mul_one]
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv A hA,
      Matrix.transpose_one, Matrix.one_mul] at h1
    exact h1
  let S : Mat4 K := A⁻¹ * B
  have hS : S.IsSymm := by
    show (A⁻¹ * B).transpose = A⁻¹ * B
    have hDT : D.transpose = A⁻¹ := by rw [hD, Matrix.transpose_transpose]
    calc (A⁻¹ * B).transpose = B.transpose * A⁻¹.transpose := Matrix.transpose_mul _ _
      _ = B.transpose * D := by rw [hD]
      _ = D.transpose * B := hDB.symm
      _ = A⁻¹ * B := by rw [hDT]
  refine ⟨A, hA, S, hS, ?_⟩
  apply Subtype.ext
  change g.val = (gCongr A hA).val * (gShear S hS).val
  rw [hg_eq, hD]
  simp only [gCongr, gShear, S, Matrix.fromBlocks_multiply, Matrix.mul_one,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.one_mul]

end StabBaseFrame

/-! ## Scaling and congruence invariance of `gtPoly` and `PassesGTAt0` -/

section ScaleAndCongr

variable {K : Type*} [Field K] [CharZero K]

theorem deriv1_scale_symm {F F' : Frame4 K → K} {c : K}
    (h : ∀ U : Mat4 K, U.IsSymm → F' (graphFrame U) = c * F (graphFrame U))
    {H : Mat4 K} (hH : H.IsSymm) :
    deriv1 (affineEval F') 0 H = c * deriv1 (affineEval F) 0 H := by
  simp only [deriv1, affineEval, zero_add, zero_sub]
  rw [h (-((2 : K) • H)) (hH.smul 2).neg, h (-H) hH.neg, h H hH, h ((2 : K) • H) (hH.smul 2)]
  ring

theorem deriv2Diag_scale_symm {F F' : Frame4 K → K} {c : K}
    (h : ∀ U : Mat4 K, U.IsSymm → F' (graphFrame U) = c * F (graphFrame U))
    {H : Mat4 K} (hH : H.IsSymm) :
    deriv2Diag (affineEval F') 0 H = c * deriv2Diag (affineEval F) 0 H := by
  simp only [deriv2Diag, affineEval, zero_add, zero_sub]
  rw [h (-((2 : K) • H)) (hH.smul 2).neg, h (-H) hH.neg, h 0 isSymm_zero, h H hH,
    h ((2 : K) • H) (hH.smul 2)]
  ring

theorem deriv2_scale_symm {F F' : Frame4 K → K} {c : K}
    (h : ∀ U : Mat4 K, U.IsSymm → F' (graphFrame U) = c * F (graphFrame U))
    {A B : Mat4 K} (hA : A.IsSymm) (hB : B.IsSymm) :
    deriv2 (affineEval F') 0 A B = c * deriv2 (affineEval F) 0 A B := by
  simp only [deriv2]
  rw [deriv2Diag_scale_symm h (hA.add hB), deriv2Diag_scale_symm h hA, deriv2Diag_scale_symm h hB]
  ring

theorem deriv3Diag_scale_symm {F F' : Frame4 K → K} {c : K}
    (h : ∀ U : Mat4 K, U.IsSymm → F' (graphFrame U) = c * F (graphFrame U))
    {H : Mat4 K} (hH : H.IsSymm) :
    deriv3Diag (affineEval F') 0 H = c * deriv3Diag (affineEval F) 0 H := by
  simp only [deriv3Diag, affineEval, zero_add, zero_sub]
  rw [h (-((2 : K) • H)) (hH.smul 2).neg, h (-H) hH.neg, h H hH, h ((2 : K) • H) (hH.smul 2)]
  ring

theorem deriv3_scale_symm {F F' : Frame4 K → K} {c : K}
    (h : ∀ U : Mat4 K, U.IsSymm → F' (graphFrame U) = c * F (graphFrame U))
    {A B C : Mat4 K} (hA : A.IsSymm) (hB : B.IsSymm) (hC : C.IsSymm) :
    deriv3 (affineEval F') 0 A B C = c * deriv3 (affineEval F) 0 A B C := by
  simp only [deriv3]
  rw [deriv3Diag_scale_symm h ((hA.add hB).add hC), deriv3Diag_scale_symm h (hA.add hB),
    deriv3Diag_scale_symm h (hA.add hC), deriv3Diag_scale_symm h (hB.add hC),
    deriv3Diag_scale_symm h hA, deriv3Diag_scale_symm h hB, deriv3Diag_scale_symm h hC]
  ring

theorem symbolMat_scale_symm {F F' : Frame4 K → K} {c : K}
    (h : ∀ U : Mat4 K, U.IsSymm → F' (graphFrame U) = c * F (graphFrame U)) :
    symbolMat (affineEval F') 0 = c • symbolMat (affineEval F) 0 := by
  ext i j
  simp only [symbolMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  exact deriv1_scale_symm h (symBasis_isSymm i j)

theorem gtPoly_scale_symm {F F' : Frame4 K → K} (hF : IsPluckerForm F) {c : K}
    (h : ∀ U : Mat4 K, U.IsSymm → F' (graphFrame U) = c * F (graphFrame U))
    (x y z : Vec4 K) :
    gtPoly (affineEval F') 0 x y z = c ^ 4 * gtPoly (affineEval F) 0 x y z := by
  have hG : symbolMat (affineEval F') 0 = c • symbolMat (affineEval F) 0 := symbolMat_scale_symm h
  have hgd : ∀ u v : Vec4 K, gDot (c • symbolMat (affineEval F) 0) u v =
      c * gDot (symbolMat (affineEval F) 0) u v := fun u v ↦ by
    simp only [gDot, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
  have hw : wVec (c • symbolMat (affineEval F) 0) x y z =
      c • wVec (symbolMat (affineEval F) 0) x y z := by
    ext i; simp only [wVec, Pi.smul_apply, smul_eq_mul, hgd]; ring
  have hrkw : rankOne (c • wVec (symbolMat (affineEval F) 0) x y z) =
      (c ^ 2) • rankOne (wVec (symbolMat (affineEval F) 0) x y z) := by
    ext i j
    simp only [rankOne, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [gtPoly, hG, hgd, hw]
  rw [deriv2_scale_symm h (rankOne_isSymm x) (rankOne_isSymm y),
    deriv2_scale_symm h (rankOne_isSymm _) (rankOne_isSymm z),
    hrkw, hF.deriv2_smul_left (c ^ 2) (rankOne_isSymm _) (rankOne_isSymm z),
    deriv3_scale_symm h (rankOne_isSymm x) (rankOne_isSymm y) (rankOne_isSymm z),
    deriv2_scale_symm h (rankOne_isSymm x) (rankOne_isSymm z),
    deriv2_scale_symm h (symOuter_isSymm x z) (rankOne_isSymm y),
    deriv2_scale_symm h (rankOne_isSymm y) (rankOne_isSymm z),
    deriv2_scale_symm h (rankOne_isSymm x) (symOuter_isSymm y z)]
  ring

theorem passesGTAt0_iff_scale_symm {F F' : Frame4 K → K} (hF : IsPluckerForm F) {c : K} (hc : c ≠ 0)
    (h : ∀ U : Mat4 K, U.IsSymm → F' (graphFrame U) = c * F (graphFrame U)) :
    PassesGTAt0 F' ↔ PassesGTAt0 F := by
  have hG := symbolMat_scale_symm h
  have hgd : ∀ u : Vec4 K, gDot (symbolMat (affineEval F') 0) u u = 0 ↔
      gDot (symbolMat (affineEval F) 0) u u = 0 := fun u ↦ by
    rw [hG]
    have : gDot (c • symbolMat (affineEval F) 0) u u = c * gDot (symbolMat (affineEval F) 0) u u := by
      simp only [gDot, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    rw [this, mul_eq_zero, or_iff_right hc]
  constructor
  · intro hp x y z hx hy hz
    have hgt := hp x y z ((hgd x).mpr hx) ((hgd y).mpr hy) ((hgd z).mpr hz)
    rw [gtPoly_scale_symm hF h] at hgt
    exact (mul_eq_zero.mp hgt).resolve_left (pow_ne_zero 4 hc)
  · intro hp x y z hx hy hz
    rw [gtPoly_scale_symm hF h, hp x y z ((hgd x).mp hx) ((hgd y).mp hy) ((hgd z).mp hz), mul_zero]

omit [CharZero K] in
/-- Pullback by `gCongr A hA` on symmetric matrices. -/
theorem spPullback_gCongr_graphFrame {F : Frame4 K → K} (hF : IsPluckerForm F)
    (A : Mat4 K) (hA : IsUnit A.det) (U : Mat4 K) :
    spPullback (gCongr A hA) F (graphFrame U) =
      A.det * F (graphFrame (A⁻¹.transpose * U * A⁻¹)) := by
  rw [spPullback, gCongr_mul_graphFrame, hF.mul_right]

omit [CharZero K] in
theorem outer4_mulVec (B : Mat4 K) (x y : Vec4 K) :
    B * outer4 x y * B.transpose = outer4 (B.mulVec x) (B.mulVec y) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, outer4, Matrix.of_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

omit [CharZero K] in
theorem gDot_congr (B G : Mat4 K) (x y : Vec4 K) :
    gDot (B * G * B.transpose) x y = gDot G (B.transpose.mulVec x) (B.transpose.mulVec y) := by
  calc gDot (B * G * B.transpose) x y
      = (B * G * B.transpose * outer4 y x).trace := (trace_mul_outer4 _ y x).symm
    _ = (B * (G * (B.transpose * outer4 y x))).trace := by simp only [Matrix.mul_assoc]
    _ = (G * (B.transpose * outer4 y x) * B).trace := Matrix.trace_mul_comm _ _
    _ = (G * (B.transpose * outer4 y x * B.transpose.transpose)).trace := by
        simp only [Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = (G * outer4 (B.transpose.mulVec y) (B.transpose.mulVec x)).trace := by
        rw [outer4_mulVec]
    _ = gDot G (B.transpose.mulVec x) (B.transpose.mulVec y) := trace_mul_outer4 _ _ _

omit [CharZero K] in
theorem rankOne_mulVec (B : Mat4 K) (x : Vec4 K) :
    B * rankOne x * B.transpose = rankOne (B.mulVec x) :=
  outer4_mulVec B x x

omit [CharZero K] in
theorem symOuter_mulVec (B : Mat4 K) (x y : Vec4 K) :
    B * symOuter x y * B.transpose = symOuter (B.mulVec x) (B.mulVec y) := by
  rw [symOuter_eq_outer4, symOuter_eq_outer4, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, outer4_mulVec, outer4_mulVec]

theorem symbolMat_gCongr {F : Frame4 K → K} (hF : IsPluckerForm F)
    (A : Mat4 K) (hA : IsUnit A.det) :
    symbolMat (affineEval (spPullback (gCongr A hA) F)) 0 =
      A.det • (A⁻¹ * symbolMat (affineEval F) 0 * A⁻¹.transpose) := by
  obtain ⟨c₀, c₄, G, S, C, M, A', hG, hS, hC, hdecomp⟩ := hF.affine_decomp
  have ⟨_, h1, hsym, _, _⟩ := affine_decomp_derivs hG hdecomp
  rw [hsym]
  have hBsym : ∀ H : Mat4 K, H.IsSymm → (A⁻¹.transpose * H * A⁻¹).IsSymm := fun H hH ↦ by
    show (A⁻¹.transpose * H * A⁻¹).transpose = A⁻¹.transpose * H * A⁻¹
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hH.eq, Matrix.mul_assoc]
  have h1' : ∀ H : Mat4 K, H.IsSymm →
      deriv1 (affineEval (spPullback (gCongr A hA) F)) 0 H =
        A.det * (G * (A⁻¹.transpose * H * A⁻¹)).trace := fun H hH ↦ by
    have heq : deriv1 (affineEval (spPullback (gCongr A hA) F)) 0 H =
        A.det * deriv1 (affineEval F) 0 (A⁻¹.transpose * H * A⁻¹) := by
      simp only [deriv1, affineEval, zero_add, zero_sub, spPullback_gCongr_graphFrame hF]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul]
      ring
    rw [heq, h1 _ (hBsym H hH)]
  have hG'sym : (A⁻¹ * G * A⁻¹.transpose).IsSymm := by
    show (A⁻¹ * G * A⁻¹.transpose).transpose = A⁻¹ * G * A⁻¹.transpose
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hG.eq, Matrix.mul_assoc]
  ext i j
  simp only [symbolMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [h1' (symBasis i j) (symBasis_isSymm i j)]
  congr 1
  calc (G * (A⁻¹.transpose * symBasis i j * A⁻¹)).trace
      = (G * A⁻¹.transpose * (symBasis i j * A⁻¹)).trace := by simp only [Matrix.mul_assoc]
    _ = ((symBasis i j * A⁻¹) * (G * A⁻¹.transpose)).trace := Matrix.trace_mul_comm _ _
    _ = (symBasis i j * (A⁻¹ * G * A⁻¹.transpose)).trace := by simp only [Matrix.mul_assoc]
    _ = (A⁻¹ * G * A⁻¹.transpose) i j := by
        rw [Matrix.trace_mul_comm, trace_symBasis hG'sym i j]

theorem gtPoly_gCongr {F : Frame4 K → K} (hF : IsPluckerForm F)
    (A : Mat4 K) (hA : IsUnit A.det) (x y z : Vec4 K) :
    gtPoly (affineEval (spPullback (gCongr A hA) F)) 0 x y z =
      A.det ^ 4 * gtPoly (affineEval F) 0
        (A⁻¹.transpose.mulVec x) (A⁻¹.transpose.mulVec y) (A⁻¹.transpose.mulVec z) := by
  let B := A⁻¹.transpose
  have hB : ∀ H : Mat4 K, A⁻¹.transpose * H * A⁻¹ = B * H * B.transpose := fun H ↦ by
    simp [B]
  have hd2 : ∀ V₁ V₂ : Mat4 K,
      deriv2 (affineEval (spPullback (gCongr A hA) F)) 0 V₁ V₂ =
        A.det * deriv2 (affineEval F) 0 (B * V₁ * B.transpose) (B * V₂ * B.transpose) := by
    intro V₁ V₂
    have hdiag : ∀ V : Mat4 K,
        deriv2Diag (affineEval (spPullback (gCongr A hA) F)) 0 V =
          A.det * deriv2Diag (affineEval F) 0 (B * V * B.transpose) := fun V ↦ by
      simp only [deriv2Diag, affineEval, zero_add, zero_sub, spPullback_gCongr_graphFrame hF, hB]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_zero, Matrix.zero_mul]
      ring
    simp only [deriv2, hdiag, Matrix.mul_add, Matrix.add_mul]
    ring
  have hd3 : ∀ V₁ V₂ V₃ : Mat4 K,
      deriv3 (affineEval (spPullback (gCongr A hA) F)) 0 V₁ V₂ V₃ =
        A.det * deriv3 (affineEval F) 0
          (B * V₁ * B.transpose) (B * V₂ * B.transpose) (B * V₃ * B.transpose) := by
    intro V₁ V₂ V₃
    have hdiag : ∀ V : Mat4 K,
        deriv3Diag (affineEval (spPullback (gCongr A hA) F)) 0 V =
          A.det * deriv3Diag (affineEval F) 0 (B * V * B.transpose) := fun V ↦ by
      simp only [deriv3Diag, affineEval, zero_add, zero_sub, spPullback_gCongr_graphFrame hF, hB]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul]
      ring
    simp only [deriv3, hdiag, Matrix.mul_add, Matrix.add_mul]
    ring
  have hG := symbolMat_gCongr hF A hA
  set G := symbolMat (affineEval F) 0
  have hgd : ∀ u v : Vec4 K,
      gDot (A.det • (A⁻¹ * G * A⁻¹.transpose)) u v =
        A.det * gDot G (B.mulVec u) (B.mulVec v) := fun u v ↦ by
    have h1 : gDot (A.det • (A⁻¹ * G * A⁻¹.transpose)) u v =
        A.det * gDot (A⁻¹ * G * A⁻¹.transpose) u v := by
      simp only [gDot, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    rw [h1, gDot_congr]
  have hw : B.mulVec (wVec (A.det • (A⁻¹ * G * A⁻¹.transpose)) x y z) =
      A.det • wVec G (B.mulVec x) (B.mulVec y) (B.mulVec z) := by
    ext i
    simp only [wVec, hgd, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  have hrkw : rankOne (A.det • wVec G (B.mulVec x) (B.mulVec y) (B.mulVec z)) =
      (A.det ^ 2) • rankOne (wVec G (B.mulVec x) (B.mulVec y) (B.mulVec z)) := by
    ext i j
    simp only [rankOne, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [gtPoly, hG, hgd, hd2, hd3, rankOne_mulVec, symOuter_mulVec, hw, hrkw]
  rw [hF.deriv2_smul_left (A.det ^ 2) (rankOne_isSymm _) (rankOne_isSymm _)]
  ring

theorem passesGTAt0_iff_gCongr {F : Frame4 K → K} (hF : IsPluckerForm F)
    (A : Mat4 K) (hA : IsUnit A.det) :
    PassesGTAt0 (spPullback (gCongr A hA) F) ↔ PassesGTAt0 F := by
  have hG := symbolMat_gCongr hF A hA
  have hgd : ∀ u : Vec4 K,
      gDot (symbolMat (affineEval (spPullback (gCongr A hA) F)) 0) u u = 0 ↔
        gDot (symbolMat (affineEval F) 0) (A⁻¹.transpose.mulVec u) (A⁻¹.transpose.mulVec u) = 0 := by
    intro u
    rw [hG]
    have h1 : gDot (A.det • (A⁻¹ * symbolMat (affineEval F) 0 * A⁻¹.transpose)) u u =
        A.det * gDot (symbolMat (affineEval F) 0) (A⁻¹.transpose.mulVec u) (A⁻¹.transpose.mulVec u) := by
      have : gDot (A.det • (A⁻¹ * symbolMat (affineEval F) 0 * A⁻¹.transpose)) u u =
          A.det * gDot (A⁻¹ * symbolMat (affineEval F) 0 * A⁻¹.transpose) u u := by
        simp only [gDot, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
      rw [this, gDot_congr]
    rw [h1, mul_eq_zero, or_iff_right hA.ne_zero]
  have hinvT : A⁻¹.transpose * A.transpose = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv A hA, Matrix.transpose_one]
  constructor
  · intro hp x y z hx hy hz
    have hmul : ∀ v : Vec4 K, A⁻¹.transpose.mulVec (A.transpose.mulVec v) = v := fun v ↦ by
      rw [Matrix.mulVec_mulVec, hinvT, Matrix.one_mulVec]
    have hgt := hp (A.transpose.mulVec x) (A.transpose.mulVec y) (A.transpose.mulVec z)
      ((hgd _).mpr (by rw [hmul]; exact hx))
      ((hgd _).mpr (by rw [hmul]; exact hy))
      ((hgd _).mpr (by rw [hmul]; exact hz))
    rw [gtPoly_gCongr hF A hA, hmul, hmul, hmul] at hgt
    exact (mul_eq_zero.mp hgt).resolve_left (pow_ne_zero 4 hA.ne_zero)
  · intro hp x y z hx hy hz
    rw [gtPoly_gCongr hF A hA,
      hp _ _ _ ((hgd x).mp hx) ((hgd y).mp hy) ((hgd z).mp hz), mul_zero]

end ScaleAndCongr

/-! ## Shear Taylor expansion, Ricci elimination, and `gtPoly` invariance -/

section ShearInvariance

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- For any `4 × 4` matrix `M`, the polynomial `t ↦ det(1 + t M)` has constant term `1` and
linear coefficient `tr(M)`. -/
theorem det_one_add_smul_poly (M : Mat4 K) :
    ∃ d₂ d₃ d₄ : K, ∀ t : K,
      (1 + t • M).det = 1 + M.trace * t + d₂ * t ^ 2 + d₃ * t ^ 3 + d₄ * t ^ 4 := by
  let P : Matrix (Fin 4) (Fin 4) (Polynomial K) :=
    Matrix.of fun i j ↦ Polynomial.C ((1 : Mat4 K) i j) + Polynomial.C (M i j) * Polynomial.X
  let d : Polynomial K := P.det
  have heval : ∀ t : K, (1 + t • M).det = d.eval t := fun t ↦ by
    have hmap : (Polynomial.evalRingHom t).mapMatrix P = 1 + t • M := by
      ext i j; simp [P]; ring
    rw [← hmap]
    exact (RingHom.map_det (Polynomial.evalRingHom t) P).symm
  have hdeg : d.natDegree ≤ 4 := by
    rw [show d = P.det from rfl, Matrix.det_apply']
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hsign : ((Equiv.Perm.sign σ : ℤ) : Polynomial K).natDegree = 0 := by simp
    rw [hsign, zero_add]
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin 4)), (P (σ i) i).natDegree ≤ 1 := fun i _ ↦ by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    exact le_trans (Polynomial.natDegree_prod_le _ _) (le_trans (Finset.sum_le_sum h1) (by simp))
  have hc0 : d.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← heval 0]; simp
  have hc1 : d.coeff 1 = M.trace := by
    rw [show d = P.det from rfl, Matrix.det_apply', ← Polynomial.lcoeff_apply, map_sum]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 4))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
        id_eq, Polynomial.lcoeff_apply]
      have hdiag : ∀ i : Fin 4, P i i = 1 + Polynomial.C (M i i) * Polynomial.X := fun i ↦ by
        simp [P]
      simp_rw [hdiag]
      have hprod1 : ∀ (T : Finset (Fin 4)),
          (∏ i ∈ T, (1 + Polynomial.C (M i i) * Polynomial.X)).coeff 1 = ∑ i ∈ T, M i i := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp [Polynomial.coeff_one]
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, add_mul, one_mul, Polynomial.coeff_add,
            ih, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
          have hc0_prod : (∏ i ∈ s, (1 + Polynomial.C (M i i) * Polynomial.X)).coeff 0 = 1 := by
            rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
            exact Finset.prod_eq_one fun i _ ↦ by simp
          rw [hc0_prod, mul_one, add_comm]
      exact hprod1 Finset.univ
    · intro σ _ hne
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_intCast_mul]
      have hex : ∃ i : Fin 4, σ i ≠ i := by
        by_contra hall; push Not at hall
        exact hne (Equiv.ext hall)
      obtain ⟨i, hi⟩ := hex
      set j := σ i
      have hij : j ≠ i := hi
      have hj : σ j ≠ j := fun h ↦ hij (σ.injective h)
      have hdvd_i : Polynomial.X ∣ P (σ i) i := by
        have h0 : (1 : Mat4 K) (σ i) i = 0 := Matrix.one_apply_ne hi
        simp only [P, Matrix.of_apply, h0, map_zero, zero_add]
        exact dvd_mul_left _ _
      have hdvd_j : Polynomial.X ∣ P (σ j) j := by
        have h0 : (1 : Mat4 K) (σ j) j = 0 := Matrix.one_apply_ne hj
        simp only [P, Matrix.of_apply, h0, map_zero, zero_add]
        exact dvd_mul_left _ _
      have hprod_dvd : Polynomial.X ^ 2 ∣ ∏ k : Fin 4, P (σ k) k := by
        have hmem_i : i ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ i
        have hmem_j : j ∈ (Finset.univ.erase i) := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase _ _ hmem_i, ← Finset.mul_prod_erase _ _ hmem_j,
          ← mul_assoc, pow_two]
        exact dvd_mul_of_dvd_left (mul_dvd_mul hdvd_i hdvd_j) _
      rcases hprod_dvd with ⟨q, hq⟩
      rw [hq, Polynomial.coeff_X_pow_mul']
      simp
    · intro h; exact (h (Finset.mem_univ 1)).elim
  refine ⟨d.coeff 2, d.coeff 3, d.coeff 4, fun t ↦ ?_⟩
  rw [heval t, Polynomial.eval_eq_sum_range' (n := 5) (Nat.lt_succ_of_le hdeg)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hc0, hc1]
  ring

/-- Exact 0-, 1-, 2-, and 3-jet of `spPullback (gShear T hT) F` at `U = 0` when `F baseFrame = 0`. -/
theorem shear_jets {F : Frame4 K → K} (hF : IsPluckerForm F) (hF0 : F baseFrame = 0)
    {T : Mat4 K} (hT : T.IsSymm) :
    let F' := spPullback (gShear T hT) F
    let G := symbolMat (affineEval F) 0
    F' baseFrame = 0 ∧
    (∀ H : Mat4 K, H.IsSymm → deriv1 (affineEval F') 0 H = (G * H).trace) ∧
    symbolMat (affineEval F') 0 = G ∧
    (∀ H : Mat4 K, H.IsSymm →
      deriv2Diag (affineEval F') 0 H =
        deriv2Diag (affineEval F) 0 H + 2 * ((T * H).trace * (G * H).trace - (G * H * T * H).trace)) ∧
    (∀ H : Mat4 K, H.IsSymm → (G * H).trace = 0 →
      deriv3Diag (affineEval F') 0 H =
        deriv3Diag (affineEval F) 0 H
          + 6 * (-(T * H).trace * (G * H * T * H).trace
            + (G * H * T * H * T * H).trace
            + (T * H).trace * (deriv2Diag (affineEval F) 0 H / 2)
            - deriv2 (affineEval F) 0 H (H * T * H))) := by
  classical
  intro F' G
  obtain ⟨c₀, c₄, G₁, S₁, C₁, M₁, A₁, hG₁, hS₁, hC₁, hdecomp⟩ := hF.affine_decomp
  have ⟨hc0, h1F, hsymF, h2F, h3F⟩ := affine_decomp_derivs hG₁ hdecomp
  have hc0_zero : c₀ = 0 := by rw [← hc0, hF0]
  have hG_eq : G = G₁ := hsymF
  have hF'0 : F' baseFrame = 0 := by
    have hmul : (gShear T hT).val * (baseFrame : Frame4 K) = baseFrame := by
      rw [baseFrame, gShear_mul_graphFrame, Matrix.mul_zero, add_zero]; rfl
    simp [F', spPullback, hmul, hF0]
  have hjet : ∀ H : Mat4 K, H.IsSymm →
      ∃ p₁ p₂ p₃ p₄ : K,
        (∀ t : K, affineEval F' (t • H) = p₁ * t + p₂ * t ^ 2 + p₃ * t ^ 3 + p₄ * t ^ 4) ∧
        p₁ = (G₁ * H).trace ∧
        p₂ = (T * H).trace * (G₁ * H).trace - (G₁ * H * T * H).trace
              + (halfWeylForm M₁ H + oppHalfWeylForm A₁ H + ricciForm S₁ H) ∧
        ((G₁ * H).trace = 0 →
          p₃ = -(T * H).trace * (G₁ * H * T * H).trace
            + (G₁ * H * T * H * T * H).trace
            + (T * H).trace * (halfWeylForm M₁ H + oppHalfWeylForm A₁ H + ricciForm S₁ H)
            - deriv2 (affineEval F) 0 H (H * T * H)
            + (C₁ * H.adjugate).trace) := by
    intro H hH
    have hF'pl : IsPluckerForm F' := hF.pullback (gShear T hT)
    obtain ⟨p₀, p₁, p₂, p₃, p₄, hp_eval⟩ : ∃ p₀ p₁ p₂ p₃ p₄ : K, ∀ t : K,
        affineEval F' (t • H) = p₀ + p₁ * t + p₂ * t ^ 2 + p₃ * t ^ 3 + p₄ * t ^ 4 := by
      have hline : ∀ t : K, graphFrame (t • H) = baseFrame + t • Matrix.fromRows 0 H := fun t ↦ by
        ext (i | i) j <;>
          simp [baseFrame, graphFrame, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      obtain ⟨p₀, p₁, p₂, p₃, p₄, h⟩ := hF'pl.linear_poly4 baseFrame (Matrix.fromRows 0 H)
      exact ⟨p₀, p₁, p₂, p₃, p₄, fun t ↦ by simp only [affineEval, hline t]; exact h t⟩
    have hp0 : p₀ = 0 := by
      have h := hp_eval 0
      simp only [zero_smul, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 4 ≠ 0), add_zero] at h
      have : affineEval F' 0 = 0 := hF'0
      rw [this] at h
      exact h.symm
    let M : Mat4 K := T * H
    let d₁ : K := M.trace
    obtain ⟨d₂, d₃, d₄, hd_eval⟩ := det_one_add_smul_poly M
    let dP : Polynomial K :=
      1 + Polynomial.C d₁ * Polynomial.X + Polynomial.C d₂ * Polynomial.X ^ 2
        + Polynomial.C d₃ * Polynomial.X ^ 3 + Polynomial.C d₄ * Polynomial.X ^ 4
    have hdP_eval : ∀ t : K, dP.eval t = (1 + t • M).det := fun t ↦ by
      rw [hd_eval t]
      simp only [dP, d₁, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    let Xmat : Matrix (Fin 4) (Fin 4) (Polynomial K) :=
      Matrix.of fun i j ↦ Polynomial.C ((1 : Mat4 K) i j) + Polynomial.C (M i j) * Polynomial.X
    let Amat : Matrix (Fin 4) (Fin 4) (Polynomial K) := Xmat.adjugate
    have hXdet : Xmat.det = dP := by
      have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
      apply Polynomial.funext
      intro t
      rw [hdP_eval t]
      have hmap : (Polynomial.evalRingHom t).mapMatrix Xmat = 1 + t • M := by
        ext i j; simp [Xmat]; ring
      rw [← hmap]
      exact RingHom.map_det (Polynomial.evalRingHom t) Xmat
    have hXA : Xmat * Amat = dP • (1 : Matrix (Fin 4) (Fin 4) (Polynomial K)) := by
      rw [← hXdet]
      exact Matrix.mul_adjugate Xmat
    -- Extract A₀, A₁, A₂ = coefficients of X^0, X^1, X^2 of Amat
    let A0 : Mat4 K := Matrix.of fun i j ↦ (Amat i j).coeff 0
    let A1 : Mat4 K := Matrix.of fun i j ↦ (Amat i j).coeff 1
    let A2 : Mat4 K := Matrix.of fun i j ↦ (Amat i j).coeff 2
    have hA_coeff : ∀ k : ℕ, ∀ i j : Fin 4,
        (Amat i j).coeff k + (if k = 0 then 0 else ∑ l, M i l * (Amat l j).coeff (k - 1)) =
          dP.coeff k * (1 : Mat4 K) i j := by
      intro k i j
      have hij := congrArg (fun p ↦ p.coeff k) (congrFun (congrFun hXA i) j)
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Xmat, Matrix.of_apply] at hij
      rw [← Polynomial.lcoeff_apply, map_sum] at hij
      have hterm : ∀ l : Fin 4,
          Polynomial.lcoeff K k ((Polynomial.C ((1 : Mat4 K) i l) +
            Polynomial.C (M i l) * Polynomial.X) * Amat l j) =
            (1 : Mat4 K) i l * (Amat l j).coeff k
              + if k = 0 then 0 else M i l * (Amat l j).coeff (k - 1) := fun l ↦ by
        rw [Polynomial.lcoeff_apply, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          mul_assoc, Polynomial.coeff_C_mul]
        cases k with
        | zero => simp
        | succ m => simp [Polynomial.coeff_X_mul]
      simp_rw [hterm] at hij
      rw [Finset.sum_add_distrib] at hij
      have hsum1 : ∑ l : Fin 4, (1 : Mat4 K) i l * (Amat l j).coeff k = (Amat i j).coeff k := by
        simp [Matrix.one_apply]
      rw [hsum1] at hij
      have hrhs : (dP * (1 : Matrix (Fin 4) (Fin 4) (Polynomial K)) i j).coeff k =
          dP.coeff k * (1 : Mat4 K) i j := by
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      rw [hrhs] at hij
      cases k with
      | zero =>
        simp only [↓reduceIte, Finset.sum_const_zero, add_zero] at hij ⊢
        exact hij
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hij ⊢
        exact hij
    have hdP0 : dP.coeff 0 = 1 := by simp [dP]
    have hdP1 : dP.coeff 1 = d₁ := by
      simp only [dP, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow]
      norm_num
    have hdP2 : dP.coeff 2 = d₂ := by
      simp only [dP, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow]
      norm_num
    have hA0 : A0 = 1 := by
      ext i j; have h := hA_coeff 0 i j; simp [A0, hdP0] at h ⊢; exact h
    have hA1 : A1 = d₁ • 1 - M := by
      ext i j
      have h := hA_coeff 1 i j
      simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, hdP1] at h
      have hsum : ∑ l : Fin 4, M i l * (Amat l j).coeff 0 = M i j := by
        have h0' : ∀ l, (Amat l j).coeff 0 = (1 : Mat4 K) l j := fun l ↦ by
          have := congrFun (congrFun hA0 l) j; simpa [A0] using this
        simp [h0', Matrix.one_apply]
      rw [hsum] at h
      simp only [A1, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination h
    have hA2 : A2 = d₂ • 1 - d₁ • M + M * M := by
      ext i j
      have h := hA_coeff 2 i j
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub, hdP2] at h
      have hsum : ∑ l : Fin 4, M i l * (Amat l j).coeff 1 = (M * (d₁ • 1 - M)) i j := by
        have h1' : ∀ l, (Amat l j).coeff 1 = (d₁ • 1 - M) l j := fun l ↦ by
          have := congrFun (congrFun hA1 l) j; simpa [A1] using this
        simp [Matrix.mul_apply, h1']
      rw [hsum, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] at h
      simp only [A2, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul] at h ⊢
      linear_combination h
    -- Polynomial matrix Wmat = X * H * Amat
    let Wmat : Matrix (Fin 4) (Fin 4) (Polynomial K) :=
      Matrix.of fun i j ↦ Polynomial.X * ∑ l, Polynomial.C (H i l) * Amat l j
    have hW_eval : ∀ t : K,
        (Polynomial.evalRingHom t).mapMatrix Wmat = (t • H) * (1 + t • M).adjugate := fun t ↦ by
      have hAeval : (Polynomial.evalRingHom t).mapMatrix Amat = (1 + t • M).adjugate := by
        have hmapX : (Polynomial.evalRingHom t).mapMatrix Xmat = 1 + t • M := by
          ext i j; simp [Xmat]; ring
        rw [← hmapX]
        exact RingHom.map_adjugate (Polynomial.evalRingHom t) Xmat
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Wmat, Matrix.of_apply,
        Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
      rw [map_mul, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      have hl := congrFun (congrFun hAeval l) j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom] at hl
      rw [hl]
    -- Polynomial identity: dP^3 * P_poly = dP^3 * tr(G1 W) + dP^2 * Q(W) + dP * tr(C1 adj W) + c4 * det W
    let Ppoly : Polynomial K :=
      Polynomial.C p₁ * Polynomial.X + Polynomial.C p₂ * Polynomial.X ^ 2
        + Polynomial.C p₃ * Polynomial.X ^ 3 + Polynomial.C p₄ * Polynomial.X ^ 4
    let G1P : Matrix (Fin 4) (Fin 4) (Polynomial K) := G₁.map Polynomial.C
    let C1P : Matrix (Fin 4) (Fin 4) (Polynomial K) := C₁.map Polynomial.C
    let S1P : Matrix (Fin 4) (Fin 4) (Polynomial K) := S₁.map Polynomial.C
    let G0P : Matrix (Fin 4) (Fin 4) (Polynomial K) := G0.map Polynomial.C
    let M1P : BinaryQuartic (Polynomial K) := fun k ↦ Polynomial.C (M₁ k)
    let A1P : BinaryQuartic (Polynomial K) := fun k ↦ Polynomial.C (A₁ k)
    let Qpoly : Polynomial K :=
      halfWeylForm M1P Wmat + oppHalfWeylForm A1P Wmat
        + ((G0P * Wmat).trace * (S1P * Wmat).trace - (G0P * Wmat * S1P * Wmat).trace)
    let LHS : Polynomial K := dP ^ 3 * Ppoly
    let RHS : Polynomial K :=
      dP ^ 3 * (G1P * Wmat).trace + dP ^ 2 * Qpoly
        + dP * (C1P * Wmat.adjugate).trace + Polynomial.C c₄ * Wmat.det
    have hpoly_eq : LHS = RHS := by
      have hne0 : dP ≠ 0 := by
        intro h0
        have := congrArg (fun p ↦ p.coeff 0) h0
        simp [hdP0] at this
      have hinf : Set.Infinite { t : K | dP.eval t ≠ 0 } := by
        have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
        have hfin : { t : K | dP.eval t = 0 }.Finite := by
          have : { t : K | dP.eval t = 0 } ⊆ ↑dP.roots.toFinset := fun t ht ↦ by
            rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne0,
              Polynomial.IsRoot.def]
            exact ht
          exact (Finset.finite_toSet _).subset this
        refine (Set.infinite_univ.sdiff hfin).mono ?_
        intro t ht; exact ht.2
      -- Both LHS and RHS agree on the infinite set {t | dP.eval t ≠ 0}
      have heq_on : ∀ t : K, dP.eval t ≠ 0 → LHS.eval t = RHS.eval t := by
        intro t ht
        have hXt : IsUnit (1 + t • M).det := by rw [← hdP_eval t]; exact isUnit_iff_ne_zero.mpr ht
        set d := (1 + t • M).det
        have hd_ne : d ≠ 0 := hXt.ne_zero
        have hL_lag : IsLagrangian ((gShear T hT).val * graphFrame (t • H)) :=
          isLagrangian_mul_sp (gShear T hT) (isLagrangian_graphFrame (hH.smul t))
        have hL_eq : (gShear T hT).val * graphFrame (t • H) =
            Matrix.fromRows (1 + t • M) (t • H) := by
          rw [gShear_mul_graphFrame, Matrix.mul_smul]
        have htop : Matrix.toRows₁ ((gShear T hT).val * graphFrame (t • H)) = 1 + t • M := by
          rw [hL_eq]; rfl
        have hbot : Matrix.toRows₂ ((gShear T hT).val * graphFrame (t • H)) = t • H := by
          rw [hL_eq]; rfl
        have htop_u : IsUnit (Matrix.toRows₁ ((gShear T hT).val * graphFrame (t • H))).det := by
          rw [htop]; exact hXt
        obtain ⟨hVsym, hVeq⟩ := lagrangian_eq_graphFrame_mul hL_lag htop_u
        set V := (t • H) * (1 + t • M)⁻¹
        have hVsym' : V.IsSymm := by simpa [htop, hbot, V] using hVsym
        have hVeq' : (gShear T hT).val * graphFrame (t • H) = graphFrame V * (1 + t • M) := by
          simpa [htop, hbot, V] using hVeq
        have hF't : F' (graphFrame (t • H)) = d * F (graphFrame V) := by
          rw [show F' (graphFrame (t • H)) = F ((gShear T hT).val * graphFrame (t • H)) from rfl,
            hVeq', hF.mul_right]
        have hW_eq_dV : (t • H) * (1 + t • M).adjugate = d • V := by
          have hinv : (1 + t • M)⁻¹ = d⁻¹ • (1 + t • M).adjugate := by
            rw [Matrix.inv_def, Ring.inverse_eq_inv']
          rw [show V = (t • H) * (1 + t • M)⁻¹ from rfl, hinv, Matrix.mul_smul, smul_smul,
            mul_inv_cancel₀ hd_ne, one_smul]
        have hLHS_eval : LHS.eval t = d ^ 3 * (d * F (graphFrame V)) := by
          have hPe : Ppoly.eval t = affineEval F' (t • H) := by
            rw [hp_eval t, hp0, zero_add]
            simp only [Ppoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, Polynomial.eval_pow]
          simp only [LHS, Polynomial.eval_mul, Polynomial.eval_pow, hdP_eval t, hPe, affineEval,
            hF't, d]
        have hRHS_eval : RHS.eval t =
            d ^ 3 * (G₁ * (d • V)).trace
              + d ^ 2 * (halfWeylForm M₁ (d • V) + oppHalfWeylForm A₁ (d • V) + ricciForm S₁ (d • V))
              + d * (C₁ * (d • V).adjugate).trace
              + c₄ * (d • V).det := by
          set W := (t • H) * (1 + t • M).adjugate
          have hW : (Polynomial.evalRingHom t).mapMatrix Wmat = W := hW_eval t
          have hWe : ∀ i j, (Wmat i j).eval t = W i j := fun i j ↦ by
            have := congrFun (congrFun hW i) j
            simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using this
          have hmap_tr : ∀ (B : Mat4 K) (N : Matrix (Fin 4) (Fin 4) (Polynomial K)),
              ((B.map Polynomial.C * N).trace).eval t =
                (B * (Polynomial.evalRingHom t).mapMatrix N).trace := fun B N ↦ by
            change (Polynomial.evalRingHom t) (B.map Polynomial.C * N).trace = _
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply,
              RingHom.mapMatrix_apply, map_sum, map_mul, Polynomial.coe_evalRingHom,
              Polynomial.eval_C]
          have hmap_Wadj : (Polynomial.evalRingHom t).mapMatrix Wmat.adjugate = W.adjugate := by
            rw [← hW]; exact RingHom.map_adjugate (Polynomial.evalRingHom t) Wmat
          have hmap_Wdet : Wmat.det.eval t = W.det := by
            rw [← hW]; exact RingHom.map_det (Polynomial.evalRingHom t) Wmat
          have hQ_eval : Qpoly.eval t =
              halfWeylForm M₁ W + oppHalfWeylForm A₁ W + ricciForm S₁ W := by
            have h1 : (halfWeylForm M1P Wmat).eval t = halfWeylForm M₁ W := by
              simp only [halfWeylForm, M1P, Polynomial.eval_add, Polynomial.eval_sub,
                Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_ofNat,
                hWe]
            have h2 : (oppHalfWeylForm A1P Wmat).eval t = oppHalfWeylForm A₁ W := by
              simp only [oppHalfWeylForm_expand, A1P, Polynomial.eval_add, Polynomial.eval_sub,
                Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_ofNat,
                hWe]
            have h3 : ((G0P * Wmat).trace * (S1P * Wmat).trace -
                (G0P * Wmat * S1P * Wmat).trace).eval t = ricciForm S₁ W := by
              have hprod : (G0P * Wmat * S1P * Wmat).trace.eval t = (G0 * W * S₁ * W).trace := by
                have he : (Polynomial.evalRingHom t).mapMatrix (G0P * Wmat * S1P * Wmat) =
                    G0 * W * S₁ * W := by
                  simp only [map_mul, hW, G0P, S1P]
                  have hCmap : ∀ B : Mat4 K,
                      (Polynomial.evalRingHom t).mapMatrix (B.map Polynomial.C) = B := fun B ↦ by
                    ext i j; simp
                  rw [hCmap, hCmap]
                rw [← he]
                change (Polynomial.evalRingHom t) (G0P * Wmat * S1P * Wmat).trace = _
                simp only [Matrix.trace, Matrix.diag, RingHom.mapMatrix_apply, Matrix.map_apply,
                  map_sum, Polynomial.coe_evalRingHom]
              simp only [Polynomial.eval_sub, Polynomial.eval_mul, G0P, S1P, hmap_tr, hW, hprod,
                ricciForm]
            simp only [Qpoly, Polynomial.eval_add, h1, h2, h3]
          simp only [RHS, G1P, C1P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, hdP_eval t, hmap_tr, hW, hQ_eval, hmap_Wadj, hmap_Wdet, hW_eq_dV, d]
        rw [hLHS_eval, hRHS_eval, hdecomp V hVsym', hc0_zero, zero_add,
          Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          halfWeylForm_smul, oppHalfWeylForm_smul, ricciForm_smul,
          trace_adjugate_smul, det_smul_four]
        ring
      by_contra hne
      have hsub_ne : LHS - RHS ≠ 0 := sub_ne_zero.mpr hne
      have hsub_zero : ∀ t ∈ { t : K | dP.eval t ≠ 0 }, t ∈ (LHS - RHS).roots.toFinset := by
        intro t ht
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, heq_on t ht, sub_self]
      have hfin : Set.Finite { t : K | dP.eval t ≠ 0 } :=
        (Finset.finite_toSet _).subset hsub_zero
      exact hinf hfin
    -- Now extract coeff 1, 2, 3 of LHS = RHS!
    have hW_c0 : ∀ i j, (Wmat i j).coeff 0 = 0 := fun i j ↦ by simp [Wmat]
    have hW_c1 : ∀ i j, (Wmat i j).coeff 1 = H i j := fun i j ↦ by
      simp only [Wmat, Matrix.of_apply, Polynomial.coeff_X_mul]
      rw [← Polynomial.lcoeff_apply, map_sum]
      have h0' : ∀ l, (Amat l j).coeff 0 = (1 : Mat4 K) l j := fun l ↦ by
        have := congrFun (congrFun hA0 l) j; simpa [A0] using this
      simp [Polynomial.lcoeff_apply, h0', Matrix.one_apply]
    have hW_c2 : ∀ i j, (Wmat i j).coeff 2 = (d₁ • H - H * M) i j := fun i j ↦ by
      simp only [Wmat, Matrix.of_apply, Polynomial.coeff_X_mul]
      rw [← Polynomial.lcoeff_apply, map_sum]
      have h1' : ∀ l, (Amat l j).coeff 1 = (d₁ • 1 - M) l j := fun l ↦ by
        have := congrFun (congrFun hA1 l) j; simpa [A1] using this
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, h1', Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Matrix.mul_apply]
      ring
    have hW_c3 : ∀ i j, (Wmat i j).coeff 3 = (d₂ • H - d₁ • (H * M) + H * M * M) i j := fun i j ↦ by
      simp only [Wmat, Matrix.of_apply, Polynomial.coeff_X_mul]
      rw [← Polynomial.lcoeff_apply, map_sum]
      have h2' : ∀ l, (Amat l j).coeff 2 = (d₂ • 1 - d₁ • M + M * M) l j := fun l ↦ by
        have := congrFun (congrFun hA2 l) j; simpa [A2] using this
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, h2', Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Matrix.one_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hHM : ∑ l, H i l * (d₁ * M l j) = d₁ * (H * M) i j := by
        simp only [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
      have hHMM : ∑ l, H i l * (M * M) l j = (H * M * M) i j := by
        rw [Matrix.mul_assoc H M M]; rfl
      rw [hHM, hHMM]; ring
    -- Note Wmat is divisible by X, so:
    --   Qpoly has coeff 0 = 0, coeff 1 = 0, coeff 2 = Q(H), coeff 3 = q(H, d₁ H - H M)
    --   (C1P * Wmat.adjugate).trace has coeff 0, 1, 2 = 0 and coeff 3 = (C₁ * H.adjugate).trace
    --   Wmat.det has coeff 0, 1, 2, 3 = 0!
    -- Helper: write Wmat = X • W1 where W1(0) = H, W1'(0) = d₁ H - H M
    let W1 : Matrix (Fin 4) (Fin 4) (Polynomial K) :=
      Matrix.of fun i j ↦ ∑ l, Polynomial.C (H i l) * Amat l j
    have hW_eq_XW1 : Wmat = (Polynomial.X : Polynomial K) • W1 := by
      ext i j; simp [Wmat, W1]
    have hW1_c0 : ∀ i j, (W1 i j).coeff 0 = H i j := fun i j ↦ by
      have := hW_c1 i j; simpa [hW_eq_XW1] using this
    have hW1_c1 : ∀ i j, (W1 i j).coeff 1 = (d₁ • H - H * M) i j := fun i j ↦ by
      have := hW_c2 i j; simpa [hW_eq_XW1] using this
    -- Coefficients of tr(G1P * Wmat)
    have htrG_c : ∀ k : ℕ, ((G1P * Wmat).trace).coeff k =
        (G₁ * Matrix.of fun i j ↦ (Wmat i j).coeff k).trace := fun k ↦ by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, G1P, Matrix.map_apply,
        Matrix.of_apply]
      rw [← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    have htrG0 : ((G1P * Wmat).trace).coeff 0 = 0 := by
      rw [htrG_c 0]
      have hmat : (Matrix.of fun i j ↦ (Wmat i j).coeff 0) = 0 := by ext i j; simp [hW_c0]
      rw [hmat, Matrix.mul_zero, Matrix.trace_zero]
    have htrG1 : ((G1P * Wmat).trace).coeff 1 = (G₁ * H).trace := by
      rw [htrG_c 1]
      have hmat : (Matrix.of fun i j ↦ (Wmat i j).coeff 1) = H := by ext i j; simp [hW_c1]
      rw [hmat]
    have htrG2 : ((G1P * Wmat).trace).coeff 2 = d₁ * (G₁ * H).trace - (G₁ * H * M).trace := by
      rw [htrG_c 2]
      have hmat : (Matrix.of fun i j ↦ (Wmat i j).coeff 2) = d₁ • H - H * M := by
        ext i j; simp [hW_c2]
      rw [hmat, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_assoc]
    have htrG3 : ((G1P * Wmat).trace).coeff 3 =
        d₂ * (G₁ * H).trace - d₁ * (G₁ * H * M).trace + (G₁ * H * M * M).trace := by
      rw [htrG_c 3]
      have hmat : (Matrix.of fun i j ↦ (Wmat i j).coeff 3) = d₂ • H - d₁ • (H * M) + H * M * M := by
        ext i j; simp [hW_c3]
      rw [hmat, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
        smul_eq_mul]
      simp only [Matrix.mul_assoc]
    -- Coefficients of Wmat.det (divisible by X^4)
    have hWdet_dvd : Polynomial.X ^ 4 ∣ Wmat.det := by
      rw [hW_eq_XW1, Matrix.det_smul, Fintype.card_fin]
      exact dvd_mul_right _ _
    have hWdet_c : ∀ k < 4, Wmat.det.coeff k = 0 := fun k hk ↦ by
      rcases hWdet_dvd with ⟨q, hq⟩
      rw [hq, Polynomial.coeff_X_pow_mul']
      simp [Nat.not_le.mpr hk]
    -- Coefficients of (C1P * Wmat.adjugate).trace (divisible by X^3)
    have hWadj_eq : Wmat.adjugate = ((Polynomial.X : Polynomial K) ^ 3) • W1.adjugate := by
      rw [hW_eq_XW1, Matrix.adjugate_smul, Fintype.card_fin]
    have htrC_eq : (C1P * Wmat.adjugate).trace = Polynomial.X ^ 3 * (C1P * W1.adjugate).trace := by
      rw [hWadj_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have htrC0 : ((C1P * Wmat.adjugate).trace).coeff 0 = 0 := by
      rw [htrC_eq, Polynomial.coeff_X_pow_mul']; simp
    have htrC1 : ((C1P * Wmat.adjugate).trace).coeff 1 = 0 := by
      rw [htrC_eq, Polynomial.coeff_X_pow_mul']; simp
    have htrC2 : ((C1P * Wmat.adjugate).trace).coeff 2 = 0 := by
      rw [htrC_eq, Polynomial.coeff_X_pow_mul']; simp
    have htrC3 : ((C1P * Wmat.adjugate).trace).coeff 3 = (C₁ * H.adjugate).trace := by
      rw [htrC_eq, Polynomial.coeff_X_pow_mul, Polynomial.coeff_zero_eq_eval_zero]
      have hW1_0 : (Polynomial.evalRingHom (0 : K)).mapMatrix W1 = H := by
        ext i j
        simp [RingHom.mapMatrix_apply, Matrix.map_apply, ← Polynomial.coeff_zero_eq_eval_zero, hW1_c0]
      have hW1adj_0 : (Polynomial.evalRingHom (0 : K)).mapMatrix W1.adjugate = H.adjugate := by
        rw [← hW1_0]; exact RingHom.map_adjugate (Polynomial.evalRingHom (0 : K)) W1
      have htr : ((C1P * W1.adjugate).trace).eval 0 = (C₁ * H.adjugate).trace := by
        rw [← hW1adj_0]
        change (Polynomial.evalRingHom (0 : K)) (C1P * W1.adjugate).trace = _
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, C1P, Matrix.map_apply,
          RingHom.mapMatrix_apply, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      exact htr
    -- Coefficients of Qpoly = X^2 * Q1 where Q1 is quadratic in W1
    let Q1 : Polynomial K :=
      halfWeylForm M1P W1 + oppHalfWeylForm A1P W1
        + ((G0P * W1).trace * (S1P * W1).trace - (G0P * W1 * S1P * W1).trace)
    have hQpoly_eq : Qpoly = Polynomial.X ^ 2 * Q1 := by
      have h1 : halfWeylForm M1P Wmat = Polynomial.X ^ 2 * halfWeylForm M1P W1 := by
        rw [hW_eq_XW1]; simp only [halfWeylForm, Matrix.smul_apply, smul_eq_mul]; ring
      have h2 : oppHalfWeylForm A1P Wmat = Polynomial.X ^ 2 * oppHalfWeylForm A1P W1 := by
        rw [hW_eq_XW1]; simp only [oppHalfWeylForm_expand, Matrix.smul_apply, smul_eq_mul]; ring
      have h3 : (G0P * Wmat).trace * (S1P * Wmat).trace - (G0P * Wmat * S1P * Wmat).trace =
          Polynomial.X ^ 2 * ((G0P * W1).trace * (S1P * W1).trace - (G0P * W1 * S1P * W1).trace) := by
        rw [hW_eq_XW1]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        ring
      simp only [Qpoly, Q1, h1, h2, h3]; ring
    have hQ0 : Qpoly.coeff 0 = 0 := by rw [hQpoly_eq, Polynomial.coeff_X_pow_mul']; simp
    have hQ1 : Qpoly.coeff 1 = 0 := by rw [hQpoly_eq, Polynomial.coeff_X_pow_mul']; simp
    have hQ2 : Qpoly.coeff 2 = halfWeylForm M₁ H + oppHalfWeylForm A₁ H + ricciForm S₁ H := by
      rw [hQpoly_eq, Polynomial.coeff_X_pow_mul, Polynomial.coeff_zero_eq_eval_zero]
      have hW1_0 : ∀ i j, (W1 i j).eval 0 = H i j := fun i j ↦ by
        rw [← Polynomial.coeff_zero_eq_eval_zero, hW1_c0]
      have h1 : (halfWeylForm M1P W1).eval 0 = halfWeylForm M₁ H := by
        simp only [halfWeylForm, M1P, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_ofNat, hW1_0]
      have h2 : (oppHalfWeylForm A1P W1).eval 0 = oppHalfWeylForm A₁ H := by
        simp only [oppHalfWeylForm_expand, A1P, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_ofNat, hW1_0]
      have h3 : ((G0P * W1).trace * (S1P * W1).trace - (G0P * W1 * S1P * W1).trace).eval 0 =
          ricciForm S₁ H := by
        have hmap0 : (Polynomial.evalRingHom (0 : K)).mapMatrix W1 = H := by
          ext i j; simp [RingHom.mapMatrix_apply, Matrix.map_apply, hW1_0]
        have hCmap : ∀ B : Mat4 K,
            (Polynomial.evalRingHom (0 : K)).mapMatrix (B.map Polynomial.C) = B := fun B ↦ by
          ext i j; simp
        have htr : ∀ B : Mat4 K, ((B.map Polynomial.C * W1).trace).eval 0 = (B * H).trace := fun B ↦ by
          change (Polynomial.evalRingHom (0 : K)) (B.map Polynomial.C * W1).trace = _
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply,
            map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, hW1_0]
        have htr4 : (G0P * W1 * S1P * W1).trace.eval 0 = (G0 * H * S₁ * H).trace := by
          have he : (Polynomial.evalRingHom (0 : K)).mapMatrix (G0P * W1 * S1P * W1) =
              G0 * H * S₁ * H := by
            simp only [map_mul, hmap0, G0P, S1P, hCmap]
          rw [← he]
          change (Polynomial.evalRingHom (0 : K)) (G0P * W1 * S1P * W1).trace = _
          simp only [Matrix.trace, Matrix.diag, RingHom.mapMatrix_apply, Matrix.map_apply,
            map_sum, Polynomial.coe_evalRingHom]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, G0P, S1P, htr, htr4, ricciForm]
      simp only [Q1, Polynomial.eval_add, h1, h2, h3]
    -- Helper: coefficients 0, 1, 2, 3 of products of polynomials
    have hmul0 : ∀ p q : Polynomial K, (p * q).coeff 0 = p.coeff 0 * q.coeff 0 :=
      Polynomial.mul_coeff_zero
    have hmul1 : ∀ p q : Polynomial K,
        (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := fun p q ↦ by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton]
    have hmul2 : ∀ p q : Polynomial K,
        (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1
          + p.coeff 2 * q.coeff 0 := fun p q ↦ by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton]; ring
    have hmul3 : ∀ p q : Polynomial K,
        (p * q).coeff 3 = p.coeff 0 * q.coeff 3 + p.coeff 1 * q.coeff 2
          + p.coeff 2 * q.coeff 1 + p.coeff 3 * q.coeff 0 := fun p q ↦ by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]; ring
    have hQ3 : Qpoly.coeff 3 =
        2 * d₁ * (halfWeylForm M₁ H + oppHalfWeylForm A₁ H + ricciForm S₁ H)
          - deriv2 (affineEval F) 0 H (H * M) := by
      have hHM_sym : (H * M).IsSymm := by
        show (H * (T * H)).transpose = H * (T * H)
        simp only [Matrix.transpose_mul, hH.eq, hT.eq, Matrix.mul_assoc]
      have hpol : deriv2 (affineEval F) 0 H (d₁ • H - H * M) =
          quadPolar (halfWeylForm M₁) H (d₁ • H - H * M)
            + quadPolar (oppHalfWeylForm A₁) H (d₁ • H - H * M)
            + quadPolar (ricciForm S₁) H (d₁ • H - H * M) := by
        simp only [deriv2, quadPolar]
        rw [h2F (H + (d₁ • H - H * M)) (hH.add ((hH.smul d₁).sub hHM_sym)),
          h2F H hH, h2F (d₁ • H - H * M) ((hH.smul d₁).sub hHM_sym)]
        ring
      have hQ1_c1 : Q1.coeff 1 =
          quadPolar (halfWeylForm M₁) H (d₁ • H - H * M)
            + quadPolar (oppHalfWeylForm A₁) H (d₁ • H - H * M)
            + quadPolar (ricciForm S₁) H (d₁ • H - H * M) := by
        have hW1_prod1 : ∀ a b c d : Fin 4,
            (W1 a b * W1 c d).coeff 1 =
              H a b * (d₁ • H - H * M) c d + (d₁ • H - H * M) a b * H c d := fun a b c d ↦ by
          rw [hmul1, hW1_c0, hW1_c1, hW1_c1, hW1_c0]
        have hW1_sq1 : ∀ a b : Fin 4,
            (W1 a b ^ 2).coeff 1 = 2 * H a b * (d₁ • H - H * M) a b := fun a b ↦ by
          rw [pow_two, hW1_prod1]; ring
        have htwo : ∀ p : Polynomial K, (2 * p).coeff 1 = 2 * p.coeff 1 := fun p ↦ by
          rw [two_mul, Polynomial.coeff_add, two_mul]
        have hfour : ∀ p : Polynomial K, (4 * p).coeff 1 = 4 * p.coeff 1 := fun p ↦ by
          rw [show (4 : Polynomial K) * p = 2 * (2 * p) by ring, htwo, htwo]; ring
        have h1 : (halfWeylForm M1P W1).coeff 1 =
            quadPolar (halfWeylForm M₁) H (d₁ • H - H * M) := by
          simp only [halfWeylForm, M1P, add_sq, mul_add, add_mul, mul_sub,
            Polynomial.coeff_add, Polynomial.coeff_sub, mul_assoc, htwo, hfour,
            Polynomial.coeff_C_mul, hW1_prod1, hW1_sq1, quadPolar, Matrix.add_apply]
          ring
        have h2 : (oppHalfWeylForm A1P W1).coeff 1 =
            quadPolar (oppHalfWeylForm A₁) H (d₁ • H - H * M) := by
          simp only [oppHalfWeylForm_expand, A1P, add_sq, mul_add, add_mul, mul_sub,
            Polynomial.coeff_add, Polynomial.coeff_sub, mul_assoc, htwo, hfour,
            Polynomial.coeff_C_mul, hW1_prod1, hW1_sq1, quadPolar, Matrix.add_apply]
          ring
        have h3 : ((G0P * W1).trace * (S1P * W1).trace - (G0P * W1 * S1P * W1).trace).coeff 1 =
            quadPolar (ricciForm S₁) H (d₁ • H - H * M) := by
          have htr_c0 : ∀ B : Mat4 K, ((B.map Polynomial.C * W1).trace).coeff 0 = (B * H).trace := fun B ↦ by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
            rw [← Polynomial.lcoeff_apply, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, hW1_c0]
          have htr_c1 : ∀ B : Mat4 K,
              ((B.map Polynomial.C * W1).trace).coeff 1 = (B * (d₁ • H - H * M)).trace := fun B ↦ by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
            rw [← Polynomial.lcoeff_apply, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, hW1_c1]
          have htr4_c1 : ((G0P * W1 * S1P * W1).trace).coeff 1 =
              (G0 * H * S₁ * (d₁ • H - H * M)).trace + (G0 * (d₁ • H - H * M) * S₁ * H).trace := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, G0P, S1P, Matrix.map_apply,
              Finset.sum_mul]
            rw [← Polynomial.lcoeff_apply, map_sum]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Polynomial.lcoeff_apply]
            have hr : Polynomial.C (G0 i l) * W1 l k * Polynomial.C (S₁ k j) * W1 j i =
                Polynomial.C (G0 i l * S₁ k j) * (W1 l k * W1 j i) := by rw [map_mul]; ring
            rw [hr, Polynomial.coeff_C_mul, hW1_prod1]
            ring
          rw [Polynomial.coeff_sub, hmul1, htr_c0 G0, htr_c1 S₁, htr_c1 G0, htr_c0 S₁, htr4_c1,
            quadPolar_ricci_eq]
          ring
        simp only [Q1, Polynomial.coeff_add, h1, h2, h3]
      have hcoeff3 : Qpoly.coeff 3 = Q1.coeff 1 := by
        rw [hQpoly_eq, show (3 : ℕ) = 2 + 1 from rfl, Polynomial.coeff_X_pow_mul]
      rw [hcoeff3, hQ1_c1, ← hpol]
      rw [IsPluckerForm.deriv2_symm (F := F) H (d₁ • H - H * M),
        hF.deriv2_sub_left (hH.smul d₁) hHM_sym hH,
        hF.deriv2_smul_left d₁ hH hH, hF.deriv2_self hH, h2F H hH,
        IsPluckerForm.deriv2_symm (F := F) (H * M) H]
      ring
    -- Helper: coefficients 0, 1, 2, 3 of dP, dP^2, dP^3, Ppoly
    have hdP2_c0 : (dP ^ 2).coeff 0 = 1 := by rw [pow_two, hmul0, hdP0, mul_one]
    have hdP2_c1 : (dP ^ 2).coeff 1 = 2 * d₁ := by rw [pow_two, hmul1, hdP0, hdP1]; ring
    have hdP3_c0 : (dP ^ 3).coeff 0 = 1 := by rw [pow_succ, hmul0, hdP2_c0, hdP0, mul_one]
    have hdP3_c1 : (dP ^ 3).coeff 1 = 3 * d₁ := by
      rw [pow_succ, hmul1, hdP2_c0, hdP2_c1, hdP0, hdP1]; ring
    have hdP3_c2 : (dP ^ 3).coeff 2 = 3 * d₂ + 3 * d₁ ^ 2 := by
      have hdP2_c2 : (dP ^ 2).coeff 2 = 2 * d₂ + d₁ ^ 2 := by
        rw [pow_two, hmul2, hdP0, hdP1, hdP2]; ring
      rw [pow_succ, hmul2, hdP2_c0, hdP2_c1, hdP2_c2, hdP0, hdP1, hdP2]; ring
    have hP0 : Ppoly.coeff 0 = 0 := by simp [Ppoly]
    have hP1 : Ppoly.coeff 1 = p₁ := by
      simp only [Ppoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_X_pow]; norm_num
    have hP2 : Ppoly.coeff 2 = p₂ := by
      simp only [Ppoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_X_pow]; norm_num
    have hP3 : Ppoly.coeff 3 = p₃ := by
      simp only [Ppoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_X_pow]; norm_num
    -- Compare coeff 1 of LHS = RHS
    have hc1 : LHS.coeff 1 = RHS.coeff 1 := congrArg (fun p ↦ p.coeff 1) hpoly_eq
    have hp1 : p₁ = (G₁ * H).trace := by
      simp only [LHS, RHS, Polynomial.coeff_add, hmul1, hWdet_c 0 (by norm_num),
        hWdet_c 1 (by norm_num), mul_zero, add_zero, hdP3_c0, hdP3_c1, hdP2_c0, hdP2_c1,
        hdP0, hdP1, hP0, hP1, htrG0, htrG1, hQ0, hQ1, htrC0, htrC1] at hc1
      linear_combination hc1
    -- Compare coeff 2 of LHS = RHS
    have hc2 : LHS.coeff 2 = RHS.coeff 2 := congrArg (fun p ↦ p.coeff 2) hpoly_eq
    have hp2 : p₂ = d₁ * (G₁ * H).trace - (G₁ * H * M).trace
        + (halfWeylForm M₁ H + oppHalfWeylForm A₁ H + ricciForm S₁ H) := by
      simp only [LHS, RHS, Polynomial.coeff_add, hmul2, hWdet_c 0 (by norm_num),
        hWdet_c 1 (by norm_num), hWdet_c 2 (by norm_num), mul_zero, add_zero,
        hdP3_c0, hdP3_c1, hdP3_c2, hdP2_c0, hdP2_c1, hdP0, hdP1,
        hP0, hP1, hP2, htrG0, htrG1, htrG2, hQ0, hQ1, hQ2, htrC0, htrC1, htrC2, hp1] at hc2
      linear_combination hc2
    -- Compare coeff 3 of LHS = RHS under (G₁ * H).trace = 0
    have hp3 : (G₁ * H).trace = 0 →
        p₃ = -d₁ * (G₁ * H * M).trace + (G₁ * H * M * M).trace
          + d₁ * (halfWeylForm M₁ H + oppHalfWeylForm A₁ H + ricciForm S₁ H)
          - deriv2 (affineEval F) 0 H (H * M) + (C₁ * H.adjugate).trace := by
      intro htr0
      have hc3 : LHS.coeff 3 = RHS.coeff 3 := congrArg (fun p ↦ p.coeff 3) hpoly_eq
      simp only [LHS, RHS, Polynomial.coeff_add, hmul3, hWdet_c 0 (by norm_num),
        hWdet_c 1 (by norm_num), hWdet_c 2 (by norm_num), hWdet_c 3 (by norm_num),
        mul_zero, add_zero, hdP3_c0, hdP3_c1, hdP3_c2, hdP2_c0, hdP2_c1, hdP0, hdP1,
        hP0, hP1, hP2, hP3, htrG0, htrG1, htrG2, htrG3, hQ0, hQ1, hQ2, hQ3,
        htrC0, htrC1, htrC2, htrC3, hp1, hp2, htr0] at hc3
      linear_combination hc3
    refine ⟨p₁, p₂, p₃, p₄, fun t ↦ by rw [hp_eval t, hp0, zero_add], hp1, ?_, ?_⟩
    · simpa only [d₁, M, Matrix.mul_assoc] using hp2
    · intro h0
      have h := hp3 h0
      simpa only [d₁, M, Matrix.mul_assoc] using h
  -- Package into deriv1, symbolMat, deriv2Diag, deriv3Diag!
  have h1' : ∀ H : Mat4 K, H.IsSymm → deriv1 (affineEval F') 0 H = (G * H).trace := by
    intro H hH
    obtain ⟨p₁, p₂, p₃, p₄, hp, hp1, _, _⟩ := hjet H hH
    have hpoly : ∀ t : K, affineEval F' (0 + t • H) =
        0 + p₁ * t + p₂ * t ^ 2 + p₃ * t ^ 3 + p₄ * t ^ 4 := fun t ↦ by
      rw [zero_add, zero_add, hp t]
    rw [deriv1_eq_of_poly4 hpoly, hp1, hG_eq]
  have hsym' : symbolMat (affineEval F') 0 = G := by
    ext i j
    simp only [symbolMat, Matrix.of_apply]
    rw [h1' (symBasis i j) (symBasis_isSymm i j), hG_eq, trace_symBasis hG₁ i j]
  have h2' : ∀ H : Mat4 K, H.IsSymm →
      deriv2Diag (affineEval F') 0 H =
        deriv2Diag (affineEval F) 0 H + 2 * ((T * H).trace * (G * H).trace - (G * H * T * H).trace) := by
    intro H hH
    obtain ⟨p₁, p₂, p₃, p₄, hp, _, hp2, _⟩ := hjet H hH
    have hpoly : ∀ t : K, affineEval F' (0 + t • H) =
        0 + p₁ * t + p₂ * t ^ 2 + p₃ * t ^ 3 + p₄ * t ^ 4 := fun t ↦ by
      rw [zero_add, zero_add, hp t]
    rw [deriv2Diag_eq_of_poly4 hpoly, hp2, h2F H hH, hG_eq]
    ring
  have h3' : ∀ H : Mat4 K, H.IsSymm → (G * H).trace = 0 →
      deriv3Diag (affineEval F') 0 H =
        deriv3Diag (affineEval F) 0 H
          + 6 * (-(T * H).trace * (G * H * T * H).trace
            + (G * H * T * H * T * H).trace
            + (T * H).trace * (deriv2Diag (affineEval F) 0 H / 2)
            - deriv2 (affineEval F) 0 H (H * T * H)) := by
    intro H hH htr0
    obtain ⟨p₁, p₂, p₃, p₄, hp, _, _, hp3⟩ := hjet H hH
    have hpoly : ∀ t : K, affineEval F' (0 + t • H) =
        0 + p₁ * t + p₂ * t ^ 2 + p₃ * t ^ 3 + p₄ * t ^ 4 := fun t ↦ by
      rw [zero_add, zero_add, hp t]
    rw [deriv3Diag_eq_of_poly4 hpoly, hp3 (by rwa [← hG_eq]), h3F H hH, h2F H hH, hG_eq]
    ring
  exact ⟨hF'0, h1', hsym', h2', h3'⟩

/-- **Lemma 3.4(iii) (Ricci/shear elimination):** applying `gShear (-S)` to a Plücker form with
linear part `G₀` cancels `ricciForm S` while keeping `c₀ = 0`, `G = G₀`, `M`, and `A` fixed. -/
theorem shear_kills_ricci {F : Frame4 K → K} (hF : IsPluckerForm F)
    {M A : BinaryQuartic K} {S C : Mat4 K} {c₄ : K}
    (hS : S.IsSymm)
    (hdecomp : ∀ U : Mat4 K, U.IsSymm →
      F (graphFrame U) =
        (G0 * U).trace + halfWeylForm M U + oppHalfWeylForm A U + ricciForm S U
          + (C * U.adjugate).trace + c₄ * U.det) :
    ∃ (C' : Mat4 K) (c₄' : K), C'.IsSymm ∧
      ∀ U : Mat4 K, U.IsSymm →
        spPullback (gShear (-S) hS.neg) F (graphFrame U) =
          (G0 * U).trace + halfWeylForm M U + oppHalfWeylForm A U
            + (C' * U.adjugate).trace + c₄' * U.det := by
  have hF0 : F baseFrame = 0 := by
    have := hdecomp 0 isSymm_zero
    simpa [baseFrame, halfWeylForm, oppHalfWeylForm, ricciForm] using this
  have hdecomp0 : ∀ U : Mat4 K, U.IsSymm →
      F (graphFrame U) =
        0 + (G0 * U).trace + halfWeylForm M U + oppHalfWeylForm A U + ricciForm S U
          + (C * U.adjugate).trace + c₄ * U.det := fun U hU ↦ by rw [zero_add, hdecomp U hU]
  have ⟨_, _, hsymF, h2F, _⟩ := affine_decomp_derivs G0_isSymm hdecomp0
  have ⟨hF'0, _, hsymF', h2F', _⟩ := shear_jets hF hF0 hS.neg
  have hF'pl : IsPluckerForm (spPullback (gShear (-S) hS.neg) F) := hF.pullback _
  obtain ⟨c₀', c₄', G', S', C', M', A', hG', hS', hC', hdec'⟩ := hF'pl.affine_decomp
  have ⟨hc0', _, hsym', h2', _⟩ := affine_decomp_derivs hG' hdec'
  have hc0_eq : c₀' = 0 := by rw [← hc0', hF'0]
  have hG_eq : G' = G0 := by rw [← hsym', hsymF', hsymF]
  have hquad_eq : ∀ U : Mat4 K, U.IsSymm →
      halfWeylForm (M' - M) U + oppHalfWeylForm (A' - A) U + ricciForm S' U = 0 := by
    intro U hU
    have h1 := h2' U hU
    have h2 := h2F' U hU
    have h3 := h2F U hU
    rw [hsymF] at h2
    have hric : ((-S) * U).trace * (G0 * U).trace - (G0 * U * (-S) * U).trace = -ricciForm S U := by
      simp only [ricciForm, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg]
      ring
    have heq2 : halfWeylForm M' U + oppHalfWeylForm A' U + ricciForm S' U =
        halfWeylForm M U + oppHalfWeylForm A U := by
      linear_combination (h2 - h1 + h3 + 2 * hric) / 2
    have hWsub : halfWeylForm (M' - M) U = halfWeylForm M' U - halfWeylForm M U := by
      simp only [halfWeylForm, Pi.sub_apply]; ring
    have hWtsub : oppHalfWeylForm (A' - A) U = oppHalfWeylForm A' U - oppHalfWeylForm A U := by
      simp only [oppHalfWeylForm_expand, Pi.sub_apply]; ring
    rw [hWsub, hWtsub]
    linear_combination heq2
  obtain ⟨hMsub, hAsub, hS'0⟩ := quad_decomp_unique hS' hquad_eq
  have hM' : M' = M := sub_eq_zero.mp hMsub
  have hA' : A' = A := sub_eq_zero.mp hAsub
  refine ⟨C', c₄', hC', fun U hU ↦ ?_⟩
  rw [hdec' U hU, hc0_eq, hG_eq, hM', hA', hS'0]
  simp [ricciForm]

/-- Exact shear invariance of `gtPoly` at `U = 0` on every `G`-null triple `(x, y, z)`. -/
theorem shear_gtPoly {F : Frame4 K → K} (hF : IsPluckerForm F) (hF0 : F baseFrame = 0)
    {T : Mat4 K} (hT : T.IsSymm) {x y z : Vec4 K}
    (hx : gDot (symbolMat (affineEval F) 0) x x = 0)
    (hy : gDot (symbolMat (affineEval F) 0) y y = 0)
    (hz : gDot (symbolMat (affineEval F) 0) z z = 0) :
    gtPoly (affineEval (spPullback (gShear T hT) F)) 0 x y z =
      gtPoly (affineEval F) 0 x y z := by
  let F' := spPullback (gShear T hT) F
  let G := symbolMat (affineEval F) 0
  have hG : G.IsSymm := symbolMat_isSymm (affineEval F) 0
  have hF'pl : IsPluckerForm F' := hF.pullback (gShear T hT)
  have ⟨_, _, hsym', h2diag', h3diag'⟩ := shear_jets hF hF0 hT
  -- Polarized deriv2 formula under shear
  have h2' : ∀ A B : Mat4 K, A.IsSymm → B.IsSymm →
      deriv2 (affineEval F') 0 A B =
        deriv2 (affineEval F) 0 A B
          + (T * A).trace * (G * B).trace + (T * B).trace * (G * A).trace
          - (G * A * T * B).trace - (G * B * T * A).trace := by
    intro A B hA hB
    simp only [deriv2]
    rw [h2diag' (A + B) (hA.add hB), h2diag' A hA, h2diag' B hB]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    ring
  -- Shorthand scalars
  let t := gDot G x y
  let r := gDot G x z
  let s := gDot G y z
  let txx := gDot T x x
  let tyy := gDot T y y
  let tzz := gDot T z z
  let txy := gDot T x y
  let txz := gDot T x z
  let tyz := gDot T y z
  have hGs : ∀ u v, gDot G v u = gDot G u v := fun u v ↦ gDot_symm hG v u
  have hTs : ∀ u v, gDot T v u = gDot T u v := fun u v ↦ gDot_symm hT v u
  let X := rankOne x; let Y := rankOne y; let Z := rankOne z
  have hX : X.IsSymm := rankOne_isSymm x
  have hY : Y.IsSymm := rankOne_isSymm y
  have hZ : Z.IsSymm := rankOne_isSymm z
  have hGX : (G * X).trace = 0 := by rw [trace_rankOne_mul]; exact hx
  have hGY : (G * Y).trace = 0 := by rw [trace_rankOne_mul]; exact hy
  have hGZ : (G * Z).trace = 0 := by rw [trace_rankOne_mul]; exact hz
  -- Evaluate h'(x,y), h'(x,z), h'(y,z)
  have hhxy : deriv2 (affineEval F') 0 X Y = deriv2 (affineEval F) 0 X Y - 2 * t * txy := by
    rw [h2' X Y hX hY, hGX, hGY, trace_rankOne_mul_rankOne, trace_rankOne_mul_rankOne]
    dsimp only [t, txy]
    rw [hGs y x, hTs y x]
    ring
  have hhxz : deriv2 (affineEval F') 0 X Z = deriv2 (affineEval F) 0 X Z - 2 * r * txz := by
    rw [h2' X Z hX hZ, hGX, hGZ, trace_rankOne_mul_rankOne, trace_rankOne_mul_rankOne]
    dsimp only [r, txz]
    rw [hGs z x, hTs z x]
    ring
  have hhyz : deriv2 (affineEval F') 0 Y Z = deriv2 (affineEval F) 0 Y Z - 2 * s * tyz := by
    rw [h2' Y Z hY hZ, hGY, hGZ, trace_rankOne_mul_rankOne, trace_rankOne_mul_rankOne]
    dsimp only [s, tyz]
    rw [hGs z y, hTs z y]
    ring
  -- Evaluate d2'(symOuter x y, Z), d2'(symOuter x z, Y), d2'(X, symOuter y z)
  have hoxyz : deriv2 (affineEval F') 0 (symOuter x y) Z =
      deriv2 (affineEval F) 0 (symOuter x y) Z + t * tzz - r * tyz - s * txz := by
    rw [h2' (symOuter x y) Z (symOuter_isSymm x y) hZ, hGZ, trace_rankOne_mul,
      trace_symOuter_mul hG, trace_symOuter_mul_rankOne, trace_rankOne_mul_symOuter]
    dsimp only [t, r, s, tzz, txz, tyz]
    rw [hGs z x, hGs z y, hTs z y, hTs z x]
    ring
  have hoxzy : deriv2 (affineEval F') 0 (symOuter x z) Y =
      deriv2 (affineEval F) 0 (symOuter x z) Y + r * tyy - t * tyz - s * txy := by
    rw [h2' (symOuter x z) Y (symOuter_isSymm x z) hY, hGY, trace_rankOne_mul,
      trace_symOuter_mul hG, trace_symOuter_mul_rankOne, trace_rankOne_mul_symOuter]
    dsimp only [t, r, s, tyy, txy, tyz]
    rw [hGs y x, hGs y z, hTs z y, hTs y x]
    ring
  have hoyxz : deriv2 (affineEval F') 0 X (symOuter y z) =
      deriv2 (affineEval F) 0 X (symOuter y z) + s * txx - t * txz - r * txy := by
    rw [h2' X (symOuter y z) hX (symOuter_isSymm y z), hGX, trace_rankOne_mul,
      trace_symOuter_mul hG, trace_symOuter_mul_rankOne, trace_rankOne_mul_symOuter]
    dsimp only [t, r, s, txx, txy, txz]
    rw [hGs y x, hGs z x, hTs y x, hTs z x]
    ring
  -- Evaluate deriv3' X Y Z by applying h3diag' to all 7 combinations of X, Y, Z!
  have htr_lin : ∀ a b c : K, (G * (a • X + b • Y + c • Z)).trace = 0 := fun a b c ↦ by
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      hGX, hGY, hGZ, mul_zero, add_zero]
  -- Helper: evaluate the delta term of h3diag' on any H = a•X + b•Y + c•Z as a polynomial in (a, b, c)
  have h3_comb : ∀ a b c : K,
      let H := a • X + b • Y + c • Z
      deriv3Diag (affineEval F') 0 H - deriv3Diag (affineEval F) 0 H =
        6 * (-(a * txx + b * tyy + c * tzz)
                * (2 * a * b * t * txy + 2 * a * c * r * txz + 2 * b * c * s * tyz)
            + (2 * a * b * (a * txx + b * tyy) * t * txy
                + 2 * a * c * (a * txx + c * tzz) * r * txz
                + 2 * b * c * (b * tyy + c * tzz) * s * tyz
                + 2 * a * b * c * (r * txy * tyz + t * txz * tyz + s * txy * txz))
            + (a * txx + b * tyy + c * tzz)
                * (a * b * deriv2 (affineEval F) 0 X Y + a * c * deriv2 (affineEval F) 0 X Z
                    + b * c * deriv2 (affineEval F) 0 Y Z)
            - (a * b * (a * txx + b * tyy) * deriv2 (affineEval F) 0 X Y
                + a * c * (a * txx + c * tzz) * deriv2 (affineEval F) 0 X Z
                + b * c * (b * tyy + c * tzz) * deriv2 (affineEval F) 0 Y Z
                + 2 * a * b * c * (tyz * deriv2 (affineEval F) 0 X (symOuter y z)
                    + txz * deriv2 (affineEval F) 0 (symOuter x z) Y
                    + txy * deriv2 (affineEval F) 0 (symOuter x y) Z))) := by
    intro a b c H
    have hH : H.IsSymm := ((hX.smul a).add (hY.smul b)).add (hZ.smul c)
    have htrH : (G * H).trace = 0 := htr_lin a b c
    have hstep := h3diag' H hH htrH
    -- Term 1: (T * H).trace
    have hTH : (T * H).trace = a * txx + b * tyy + c * tzz := by
      simp only [H, X, Y, Z, txx, tyy, tzz, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul, trace_rankOne_mul]
    -- Term 2: (G * H * T * H).trace
    have hGHTH : (G * H * T * H).trace =
        2 * a * b * t * txy + 2 * a * c * r * txz + 2 * b * c * s * tyz := by
      have hx' : gDot G x x = 0 := hx
      have hy' : gDot G y y = 0 := hy
      have hz' : gDot G z z = 0 := hz
      simp only [H, X, Y, Z, t, r, s, txy, txz, tyz, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        trace_rankOne_mul_rankOne, hx', hy', hz', hGs y x, hGs z x, hGs z y, hTs y x, hTs z x,
        hTs z y]
      ring
    -- Term 3: (G * H * T * H * T * H).trace
    have hGHTHTH : (G * H * T * H * T * H).trace =
        2 * a * b * (a * txx + b * tyy) * t * txy
          + 2 * a * c * (a * txx + c * tzz) * r * txz
          + 2 * b * c * (b * tyy + c * tzz) * s * tyz
          + 2 * a * b * c * (r * txy * tyz + t * txz * tyz + s * txy * txz) := by
      have hx' : gDot G x x = 0 := hx
      have hy' : gDot G y y = 0 := hy
      have hz' : gDot G z z = 0 := hz
      simp only [H, X, Y, Z, t, r, s, txx, tyy, tzz, txy, txz, tyz, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        trace_rankOne_triple, hx', hy', hz', hGs y x, hGs z x, hGs z y, hTs y x, hTs z x,
        hTs z y]
      ring
    -- Term 4: deriv2Diag (affineEval F) 0 H / 2
    have hQ : deriv2Diag (affineEval F) 0 H / 2 =
        a * b * deriv2 (affineEval F) 0 X Y + a * c * deriv2 (affineEval F) 0 X Z
          + b * c * deriv2 (affineEval F) 0 Y Z := by
      have hself := hF.deriv2_self hH
      rw [← hself]
      have hsym2 := IsPluckerForm.deriv2_symm (F := F)
      simp only [H]
      rw [hF.deriv2_add_left ((hX.smul a).add (hY.smul b)) (hZ.smul c) hH,
        hF.deriv2_add_left (hX.smul a) (hY.smul b) hH,
        hF.deriv2_smul_left a hX hH, hF.deriv2_smul_left b hY hH, hF.deriv2_smul_left c hZ hH]
      have hright : ∀ U : Mat4 K, U.IsSymm →
          deriv2 (affineEval F) 0 U (a • X + b • Y + c • Z) =
            a * deriv2 (affineEval F) 0 U X + b * deriv2 (affineEval F) 0 U Y
              + c * deriv2 (affineEval F) 0 U Z := fun U hU ↦ by
        rw [hF.deriv2_add_right hU ((hX.smul a).add (hY.smul b)) (hZ.smul c),
          hF.deriv2_add_right hU (hX.smul a) (hY.smul b),
          hF.deriv2_smul_right a hU hX, hF.deriv2_smul_right b hU hY, hF.deriv2_smul_right c hU hZ]
      rw [hright X hX, hright Y hY, hright Z hZ,
        hF.deriv2_rankOne_self x, hF.deriv2_rankOne_self y, hF.deriv2_rankOne_self z,
        hsym2 Y X, hsym2 Z X, hsym2 Z Y]
      ring
    -- Term 5: deriv2 (affineEval F) 0 H (H * T * H)
    have hHTH_eq : H * T * H =
        (a ^ 2 * txx) • X + (b ^ 2 * tyy) • Y + (c ^ 2 * tzz) • Z
          + (2 * a * b * txy) • symOuter x y
          + (2 * a * c * txz) • symOuter x z
          + (2 * b * c * tyz) • symOuter y z := by
      have hxy := rankOne_mul_symm_mul_rankOne hT x y
      have hxz := rankOne_mul_symm_mul_rankOne hT x z
      have hyz := rankOne_mul_symm_mul_rankOne hT y z
      have hxx := rankOne_mul_symm_mul_rankOne_self T x
      have hyy := rankOne_mul_symm_mul_rankOne_self T y
      have hzz := rankOne_mul_symm_mul_rankOne_self T z
      ext i j
      simp only [H, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hxy' := congrFun (congrFun hxy i) j
      have hxz' := congrFun (congrFun hxz i) j
      have hyz' := congrFun (congrFun hyz i) j
      have hxx' := congrFun (congrFun hxx i) j
      have hyy' := congrFun (congrFun hyy i) j
      have hzz' := congrFun (congrFun hzz i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hxy' hxz' hyz' hxx' hyy' hzz'
      linear_combination a ^ 2 * hxx' + b ^ 2 * hyy' + c ^ 2 * hzz'
        + a * b * hxy' + a * c * hxz' + b * c * hyz'
    -- Need deriv2 F 0 X (symOuter x y) = 0? WAIT! Does it vanish?!
    -- YES! Look: H = x x^T + t * (x y^T + y x^T)/2 = x (x + t y)^T + O(t^2) is rank 1 to first order!
    -- Wait: let's prove deriv2 F 0 (rankOne x) (symOuter x y) = 0 directly!
    have hX_oxy : ∀ u v : Vec4 K, deriv2 (affineEval F) 0 (rankOne u) (symOuter u v) = 0 := by
      intro u v
      have h0 : ∀ s : K, deriv2Diag (affineEval F) 0 (rankOne (u + s • v)) = 0 := fun s ↦
        hF.deriv2Diag_rankOne (u + s • v)
      have hrk : ∀ s : K, rankOne (u + s • v) =
          rankOne u + (2 * s) • symOuter u v + (s ^ 2) • rankOne v := fun s ↦ by
        ext i j; simp [rankOne, symOuter]; ring
      have heval : ∀ s : K,
          (4 * s) * deriv2 (affineEval F) 0 (rankOne u) (symOuter u v)
            + (2 * s ^ 2) * deriv2 (affineEval F) 0 (rankOne u) (rankOne v)
            + (4 * s ^ 2) * deriv2 (affineEval F) 0 (symOuter u v) (symOuter u v)
            + (4 * s ^ 3) * deriv2 (affineEval F) 0 (symOuter u v) (rankOne v) = 0 := by
        intro s
        have h := h0 s
        set U1 := rankOne u + (2 * s) • symOuter u v + (s ^ 2) • rankOne v
        have hU1 : U1.IsSymm :=
          ((rankOne_isSymm u).add ((symOuter_isSymm u v).smul _)).add ((rankOne_isSymm v).smul _)
        rw [hrk s, ← hF.deriv2_self hU1] at h
        have hsym2 := IsPluckerForm.deriv2_symm (F := F)
        have hR : ∀ A : Mat4 K, A.IsSymm →
            deriv2 (affineEval F) 0 A U1 =
              deriv2 (affineEval F) 0 A (rankOne u)
                + (2 * s) * deriv2 (affineEval F) 0 A (symOuter u v)
                + (s ^ 2) * deriv2 (affineEval F) 0 A (rankOne v) := fun A hA ↦ by
          dsimp only [U1]
          rw [hF.deriv2_add_right hA ((rankOne_isSymm u).add ((symOuter_isSymm u v).smul _))
              ((rankOne_isSymm v).smul _),
            hF.deriv2_add_right hA (rankOne_isSymm u) ((symOuter_isSymm u v).smul _),
            hF.deriv2_smul_right _ hA (symOuter_isSymm u v),
            hF.deriv2_smul_right _ hA (rankOne_isSymm v)]
        rw [show deriv2 (affineEval F) 0 U1 U1 =
            deriv2 (affineEval F) 0 (rankOne u) U1
              + (2 * s) * deriv2 (affineEval F) 0 (symOuter u v) U1
              + (s ^ 2) * deriv2 (affineEval F) 0 (rankOne v) U1 by
          dsimp only [U1]
          rw [hF.deriv2_add_left ((rankOne_isSymm u).add ((symOuter_isSymm u v).smul _))
              ((rankOne_isSymm v).smul _) hU1,
            hF.deriv2_add_left (rankOne_isSymm u) ((symOuter_isSymm u v).smul _) hU1,
            hF.deriv2_smul_left _ (symOuter_isSymm u v) hU1,
            hF.deriv2_smul_left _ (rankOne_isSymm v) hU1]] at h
        rw [hR _ (rankOne_isSymm u), hR _ (symOuter_isSymm u v), hR _ (rankOne_isSymm v),
          hF.deriv2_rankOne_self u, hF.deriv2_rankOne_self v,
          hsym2 (symOuter u v) (rankOne u), hsym2 (rankOne v) (rankOne u),
          hsym2 (rankOne v) (symOuter u v)] at h
        linear_combination h
      have h1 := heval 1
      have hm1 := heval (-1)
      have h2 := heval 2
      have hm2 := heval (-2)
      -- 8*(h1 - hm1) - (h2 - hm2) = 48 * deriv2 (rankOne u) (symOuter u v) = 0
      have h48 : (48 : K) * deriv2 (affineEval F) 0 (rankOne u) (symOuter u v) = 0 := by
        linear_combination 8 * (h1 - hm1) - (h2 - hm2)
      exact (mul_eq_zero.mp h48).resolve_left (by norm_num)
    have hsymO : ∀ u v : Vec4 K, symOuter v u = symOuter u v := fun u v ↦ by
      ext i j; simp [symOuter]; ring
    have hHTH : deriv2 (affineEval F) 0 H (H * T * H) =
        a * b * (a * txx + b * tyy) * deriv2 (affineEval F) 0 X Y
          + a * c * (a * txx + c * tzz) * deriv2 (affineEval F) 0 X Z
          + b * c * (b * tyy + c * tzz) * deriv2 (affineEval F) 0 Y Z
          + 2 * a * b * c * (tyz * deriv2 (affineEval F) 0 X (symOuter y z)
              + txz * deriv2 (affineEval F) 0 (symOuter x z) Y
              + txy * deriv2 (affineEval F) 0 (symOuter x y) Z) := by
      rw [hHTH_eq]
      have hsym2 := IsPluckerForm.deriv2_symm (F := F)
      have hR : ∀ U : Mat4 K, U.IsSymm →
          deriv2 (affineEval F) 0 U
            ((a ^ 2 * txx) • X + (b ^ 2 * tyy) • Y + (c ^ 2 * tzz) • Z
              + (2 * a * b * txy) • symOuter x y
              + (2 * a * c * txz) • symOuter x z
              + (2 * b * c * tyz) • symOuter y z) =
            (a ^ 2 * txx) * deriv2 (affineEval F) 0 U X
              + (b ^ 2 * tyy) * deriv2 (affineEval F) 0 U Y
              + (c ^ 2 * tzz) * deriv2 (affineEval F) 0 U Z
              + (2 * a * b * txy) * deriv2 (affineEval F) 0 U (symOuter x y)
              + (2 * a * c * txz) * deriv2 (affineEval F) 0 U (symOuter x z)
              + (2 * b * c * tyz) * deriv2 (affineEval F) 0 U (symOuter y z) := fun U hU ↦ by
        rw [hF.deriv2_add_right hU
              (((((hX.smul _).add (hY.smul _)).add (hZ.smul _)).add
                ((symOuter_isSymm x y).smul _)).add ((symOuter_isSymm x z).smul _))
              ((symOuter_isSymm y z).smul _),
          hF.deriv2_add_right hU
              ((((hX.smul _).add (hY.smul _)).add (hZ.smul _)).add
                ((symOuter_isSymm x y).smul _))
              ((symOuter_isSymm x z).smul _),
          hF.deriv2_add_right hU
              (((hX.smul _).add (hY.smul _)).add (hZ.smul _))
              ((symOuter_isSymm x y).smul _),
          hF.deriv2_add_right hU
              ((hX.smul _).add (hY.smul _))
              (hZ.smul _),
          hF.deriv2_add_right hU (hX.smul _) (hY.smul _),
          hF.deriv2_smul_right _ hU hX, hF.deriv2_smul_right _ hU hY,
          hF.deriv2_smul_right _ hU hZ,
          hF.deriv2_smul_right _ hU (symOuter_isSymm x y),
          hF.deriv2_smul_right _ hU (symOuter_isSymm x z),
          hF.deriv2_smul_right _ hU (symOuter_isSymm y z)]
      have hHTH_sym : ((a ^ 2 * txx) • X + (b ^ 2 * tyy) • Y + (c ^ 2 * tzz) • Z
          + (2 * a * b * txy) • symOuter x y + (2 * a * c * txz) • symOuter x z
          + (2 * b * c * tyz) • symOuter y z).IsSymm :=
        (((((hX.smul _).add (hY.smul _)).add (hZ.smul _)).add ((symOuter_isSymm x y).smul _)).add
          ((symOuter_isSymm x z).smul _)).add ((symOuter_isSymm y z).smul _)
      dsimp only [H]
      rw [hF.deriv2_add_left ((hX.smul a).add (hY.smul b)) (hZ.smul c) hHTH_sym,
        hF.deriv2_add_left (hX.smul a) (hY.smul b) hHTH_sym,
        hF.deriv2_smul_left a hX hHTH_sym, hF.deriv2_smul_left b hY hHTH_sym,
        hF.deriv2_smul_left c hZ hHTH_sym,
        hR X hX, hR Y hY, hR Z hZ,
        hF.deriv2_rankOne_self x, hF.deriv2_rankOne_self y, hF.deriv2_rankOne_self z]
      have hX_xy : deriv2 (affineEval F) 0 X (symOuter x y) = 0 := hX_oxy x y
      have hY_xy : deriv2 (affineEval F) 0 Y (symOuter x y) = 0 := by
        rw [← hsymO x y]; exact hX_oxy y x
      have hX_xz : deriv2 (affineEval F) 0 X (symOuter x z) = 0 := hX_oxy x z
      have hZ_xz : deriv2 (affineEval F) 0 Z (symOuter x z) = 0 := by
        rw [← hsymO x z]; exact hX_oxy z x
      have hY_yz : deriv2 (affineEval F) 0 Y (symOuter y z) = 0 := hX_oxy y z
      have hZ_yz : deriv2 (affineEval F) 0 Z (symOuter y z) = 0 := by
        rw [← hsymO y z]; exact hX_oxy z y
      rw [hX_xy, hY_xy, hX_xz, hZ_xz, hY_yz, hZ_yz,
        hsym2 Y X, hsym2 Z X, hsym2 Z Y,
        hsym2 Z (symOuter x y), hsym2 Y (symOuter x z)]
      ring
    rw [hstep, hTH, hGHTH, hGHTHTH, hQ, hHTH]
    ring
  have hd3' : deriv3 (affineEval F') 0 X Y Z =
      deriv3 (affineEval F) 0 X Y Z
        - 2 * (tzz * t * txy + tyy * r * txz + txx * s * tyz)
        + 2 * (r * txy * tyz + t * txz * tyz + s * txy * txz)
        + (tzz * deriv2 (affineEval F) 0 X Y + tyy * deriv2 (affineEval F) 0 X Z
            + txx * deriv2 (affineEval F) 0 Y Z)
        - 2 * (tyz * deriv2 (affineEval F) 0 X (symOuter y z)
            + txz * deriv2 (affineEval F) 0 (symOuter x z) Y
            + txy * deriv2 (affineEval F) 0 (symOuter x y) Z) := by
    have h111 := h3_comb 1 1 1
    have h110 := h3_comb 1 1 0
    have h101 := h3_comb 1 0 1
    have h011 := h3_comb 0 1 1
    have h100 := h3_comb 1 0 0
    have h010 := h3_comb 0 1 0
    have h001 := h3_comb 0 0 1
    simp only [one_smul, zero_smul, add_zero, zero_add] at h111 h110 h101 h011 h100 h010 h001
    simp only [deriv3]
    linear_combination (h111 - h110 - h101 - h011 + h100 + h010 + h001) / 6
  -- Combine into gtPoly!
  simp only [gtPoly, hsym']
  rw [hF'pl.deriv2_wVec G x y z, hF.deriv2_wVec G x y z]
  change -(1 / 2 : K) * deriv2 (affineEval F') 0 X Y *
      (s ^ 2 * deriv2 (affineEval F') 0 X Z - 2 * r * s * deriv2 (affineEval F') 0 (symOuter x y) Z
        + r ^ 2 * deriv2 (affineEval F') 0 Y Z)
      - t * r * s * deriv3 (affineEval F') 0 X Y Z
      + t * s * deriv2 (affineEval F') 0 X Z * deriv2 (affineEval F') 0 (symOuter x z) Y
      + t * r * deriv2 (affineEval F') 0 Y Z * deriv2 (affineEval F') 0 X (symOuter y z)
      - (1 / 2 : K) * t ^ 2 * deriv2 (affineEval F') 0 X Z * deriv2 (affineEval F') 0 Y Z =
    -(1 / 2 : K) * deriv2 (affineEval F) 0 X Y *
      (s ^ 2 * deriv2 (affineEval F) 0 X Z - 2 * r * s * deriv2 (affineEval F) 0 (symOuter x y) Z
        + r ^ 2 * deriv2 (affineEval F) 0 Y Z)
      - t * r * s * deriv3 (affineEval F) 0 X Y Z
      + t * s * deriv2 (affineEval F) 0 X Z * deriv2 (affineEval F) 0 (symOuter x z) Y
      + t * r * deriv2 (affineEval F) 0 Y Z * deriv2 (affineEval F) 0 X (symOuter y z)
      - (1 / 2 : K) * t ^ 2 * deriv2 (affineEval F) 0 X Z * deriv2 (affineEval F) 0 Y Z
  rw [hhxy, hhxz, hhyz, hoxyz, hoxzy, hoyxz, hd3']
  ring

theorem passesGTAt0_iff_gShear {F : Frame4 K → K} (hF : IsPluckerForm F) (hF0 : F baseFrame = 0)
    {T : Mat4 K} (hT : T.IsSymm) :
    PassesGTAt0 (spPullback (gShear T hT) F) ↔ PassesGTAt0 F := by
  have ⟨_, _, hsym', _, _⟩ := shear_jets hF hF0 hT
  constructor
  · intro hp x y z hx hy hz
    rw [← shear_gtPoly hF hF0 hT hx hy hz]
    exact hp x y z (by rwa [hsym']) (by rwa [hsym']) (by rwa [hsym'])
  · intro hp x y z hx hy hz
    rw [hsym'] at hx hy hz
    rw [shear_gtPoly hF hF0 hT hx hy hz]
    exact hp x y z hx hy hz

end ShearInvariance

/-! ## Chart-independence and full `Sp(8, K)`-invariance of `IsGTIntegrable` -/

section GlobalInvariance

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem spPullback_mul (g₁ g₂ : symplecticGroup (Fin 4) K) (F : Frame4 K → K) :
    spPullback (g₁ * g₂) F = spPullback g₂ (spPullback g₁ F) := by
  funext L; simp [spPullback, Matrix.mul_assoc]

omit [CharZero K] in
theorem spPullback_one (F : Frame4 K → K) : spPullback (1 : symplecticGroup (Fin 4) K) F = F := by
  funext L; simp [spPullback]

/-- **Lemma 2.3(ii) (Chart-independence at `L₀`):** any `k ∈ Stab_{Sp(8)}(L₀)` preserves
nondegeneracy of the symbol and `PassesGTAt0`. -/
theorem stab_baseFrame_preserves_symbol_det {F : Frame4 K → K} (hF : IsPluckerForm F)
    (hF0 : F baseFrame = 0) {k : symplecticGroup (Fin 4) K}
    (hk : Matrix.toRows₂ (k.val * baseFrame) = 0) :
    (symbolMat (affineEval (spPullback k F)) 0).det ≠ 0 ↔
      (symbolMat (affineEval F) 0).det ≠ 0 := by
  obtain ⟨A, hA, S, hS, rfl⟩ := stab_baseFrame_decomp hk
  rw [spPullback_mul]
  have hF1 : IsPluckerForm (spPullback (gCongr A hA) F) := hF.pullback _
  have hF10 : spPullback (gCongr A hA) F baseFrame = 0 := by
    rw [baseFrame, spPullback_gCongr_graphFrame hF A hA 0]
    simp only [Matrix.mul_zero, Matrix.zero_mul]
    rw [show graphFrame (0 : Mat4 K) = baseFrame from rfl, hF0, mul_zero]
  have ⟨_, _, hsymS, _, _⟩ := shear_jets hF1 hF10 hS
  rw [hsymS, symbolMat_gCongr hF A hA, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  simp [hA.ne_zero]

theorem stab_baseFrame_preserves_passesGTAt0 {F : Frame4 K → K} (hF : IsPluckerForm F)
    (hF0 : F baseFrame = 0) {k : symplecticGroup (Fin 4) K}
    (hk : Matrix.toRows₂ (k.val * baseFrame) = 0) :
    PassesGTAt0 (spPullback k F) ↔ PassesGTAt0 F := by
  obtain ⟨A, hA, S, hS, rfl⟩ := stab_baseFrame_decomp hk
  rw [spPullback_mul]
  have hF1 : IsPluckerForm (spPullback (gCongr A hA) F) := hF.pullback _
  have hF10 : spPullback (gCongr A hA) F baseFrame = 0 := by
    rw [baseFrame, spPullback_gCongr_graphFrame hF A hA 0]
    simp only [Matrix.mul_zero, Matrix.zero_mul]
    rw [show graphFrame (0 : Mat4 K) = baseFrame from rfl, hF0, mul_zero]
  rw [passesGTAt0_iff_gShear hF1 hF10 hS, passesGTAt0_iff_gCongr hF A hA]

omit [CharZero K] in
/-- If two elements `g₁, g₂ ∈ Sp(8, K)` both send the same Lagrangian frame `L` to `L₀`,
then `k = g₁ * g₂⁻¹` stabilizes `L₀`. -/
theorem mul_inv_stab_baseFrame {L : Frame4 K} (hL : IsLagrangian L)
    {g₁ g₂ : symplecticGroup (Fin 4) K}
    (hg₁ : Matrix.toRows₂ (g₁.val * L) = 0) (hg₂ : Matrix.toRows₂ (g₂.val * L) = 0) :
    Matrix.toRows₂ ((g₁ * g₂⁻¹).val * baseFrame) = 0 := by
  have hL₁ := isLagrangian_mul_sp g₁ hL
  have hL₂ := isLagrangian_mul_sp g₂ hL
  obtain ⟨_, h1eq⟩ := toRows₂_zero_iff_eq_baseFrame_mul hL₁ hg₁
  obtain ⟨hX₂, h2eq⟩ := toRows₂_zero_iff_eq_baseFrame_mul hL₂ hg₂
  set X₁ := Matrix.toRows₁ (g₁.val * L)
  set X₂ := Matrix.toRows₁ (g₂.val * L)
  have hmul : (g₁ * g₂⁻¹).val * baseFrame = baseFrame * (X₁ * X₂⁻¹) := by
    have hg2inv : g₂⁻¹.val * (g₂.val * L) = L := by
      have : g₂⁻¹.val * g₂.val = 1 := congrArg Subtype.val (inv_mul_cancel g₂)
      rw [← Matrix.mul_assoc, this, Matrix.one_mul]
    have hbase : g₂⁻¹.val * (baseFrame : Frame4 K) = L * X₂⁻¹ := by
      calc g₂⁻¹.val * (baseFrame : Frame4 K)
          = (g₂⁻¹.val * (baseFrame : Frame4 K)) * (X₂ * X₂⁻¹) := by
            rw [Matrix.mul_nonsing_inv X₂ hX₂, Matrix.mul_one]
        _ = ((g₂⁻¹.val * (baseFrame : Frame4 K)) * X₂) * X₂⁻¹ := by
            rw [Matrix.mul_assoc (g₂⁻¹.val * (baseFrame : Frame4 K)) X₂ X₂⁻¹]
        _ = (g₂⁻¹.val * ((baseFrame : Frame4 K) * X₂)) * X₂⁻¹ := by
            rw [Matrix.mul_assoc g₂⁻¹.val (baseFrame : Frame4 K) X₂]
        _ = (g₂⁻¹.val * (g₂.val * L)) * X₂⁻¹ := by rw [← h2eq]
        _ = L * X₂⁻¹ := by rw [hg2inv]
    calc (g₁ * g₂⁻¹).val * baseFrame
        = g₁.val * (g₂⁻¹.val * baseFrame) := by simp [Matrix.mul_assoc]
      _ = g₁.val * (L * X₂⁻¹) := by rw [hbase]
      _ = (g₁.val * L) * X₂⁻¹ := by rw [Matrix.mul_assoc]
      _ = (baseFrame * X₁) * X₂⁻¹ := by rw [h1eq]
      _ = baseFrame * (X₁ * X₂⁻¹) := by rw [Matrix.mul_assoc]
  rw [hmul]
  ext i j
  simp [baseFrame, graphFrame, Matrix.toRows₂, Matrix.fromRows_apply_inr, Matrix.mul_apply]

/-- Chart-independence of `PassesGTAt0` at any point `L` of `{F = 0}`. -/
theorem passesGTAt0_chart_indep {F : Frame4 K → K} (hF : IsPluckerForm F)
    {L : Frame4 K} (hL : IsLagrangian L) (hFL : F L = 0)
    {g₁ g₂ : symplecticGroup (Fin 4) K}
    (hg₁ : Matrix.toRows₂ (g₁.val * L) = 0) (hg₂ : Matrix.toRows₂ (g₂.val * L) = 0) :
    PassesGTAt0 (spPullback g₁⁻¹ F) ↔ PassesGTAt0 (spPullback g₂⁻¹ F) := by
  have hk : Matrix.toRows₂ ((g₁ * g₂⁻¹).val * baseFrame) = 0 :=
    mul_inv_stab_baseFrame hL hg₁ hg₂
  have hF1 : IsPluckerForm (spPullback g₁⁻¹ F) := hF.pullback _
  have hF10 : spPullback g₁⁻¹ F baseFrame = 0 := by
    obtain ⟨hX₁, h1eq⟩ := toRows₂_zero_iff_eq_baseFrame_mul (isLagrangian_mul_sp g₁ hL) hg₁
    have hinv : g₁⁻¹.val * (g₁.val * L) = L := by
      have : g₁⁻¹.val * g₁.val = 1 := congrArg Subtype.val (inv_mul_cancel g₁)
      rw [← Matrix.mul_assoc, this, Matrix.one_mul]
    have hbase : g₁⁻¹.val * (baseFrame : Frame4 K) = L * (Matrix.toRows₁ (g₁.val * L))⁻¹ := by
      calc g₁⁻¹.val * (baseFrame : Frame4 K)
          = (g₁⁻¹.val * (baseFrame : Frame4 K)) *
              (Matrix.toRows₁ (g₁.val * L) * (Matrix.toRows₁ (g₁.val * L))⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hX₁, Matrix.mul_one]
        _ = ((g₁⁻¹.val * (baseFrame : Frame4 K)) * Matrix.toRows₁ (g₁.val * L)) *
              (Matrix.toRows₁ (g₁.val * L))⁻¹ := by
            rw [Matrix.mul_assoc (g₁⁻¹.val * (baseFrame : Frame4 K))]
        _ = (g₁⁻¹.val * ((baseFrame : Frame4 K) * Matrix.toRows₁ (g₁.val * L))) *
              (Matrix.toRows₁ (g₁.val * L))⁻¹ := by
            rw [Matrix.mul_assoc g₁⁻¹.val (baseFrame : Frame4 K)]
        _ = (g₁⁻¹.val * (g₁.val * L)) * (Matrix.toRows₁ (g₁.val * L))⁻¹ := by rw [← h1eq]
        _ = L * (Matrix.toRows₁ (g₁.val * L))⁻¹ := by rw [hinv]
    rw [spPullback, hbase, hF.mul_right, hFL, mul_zero]
  have hfac : spPullback g₂⁻¹ F = spPullback (g₁ * g₂⁻¹) (spPullback g₁⁻¹ F) := by
    rw [← spPullback_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [hfac, stab_baseFrame_preserves_passesGTAt0 hF1 hF10 hk]

omit [CharZero K] in
/-- `Sp(8, K)`-invariance of `IsNondegenPoint`. -/
theorem isNondegenPoint_spPullback {F : Frame4 K → K} (g : symplecticGroup (Fin 4) K)
    {L : Frame4 K} :
    IsNondegenPoint (spPullback g F) L ↔ IsNondegenPoint F (g.val * L) := by
  constructor
  · rintro ⟨hL, hFL, h, hh, hdet⟩
    refine ⟨isLagrangian_mul_sp g hL, hFL, h * g⁻¹, ?_, ?_⟩
    · have : (h * g⁻¹).val * (g.val * L) = h.val * L := by
        have hg : g⁻¹.val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
        calc (h * g⁻¹).val * (g.val * L) = h.val * (g⁻¹.val * g.val) * L := by
              simp [Matrix.mul_assoc]
          _ = h.val * L := by rw [hg, Matrix.mul_one]
      rw [this]; exact hh
    · have heq : spPullback (h * g⁻¹)⁻¹ F = spPullback h⁻¹ (spPullback g F) := by
        rw [_root_.mul_inv_rev, inv_inv, spPullback_mul]
      rw [heq]; exact hdet
  · rintro ⟨hL, hFL, h, hh, hdet⟩
    have hL0 : IsLagrangian L := by
      have : g⁻¹.val * (g.val * L) = L := by
        have hg : g⁻¹.val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
        rw [← Matrix.mul_assoc, hg, Matrix.one_mul]
      rw [← this]; exact isLagrangian_mul_sp g⁻¹ hL
    refine ⟨hL0, hFL, h * g, ?_, ?_⟩
    · simpa [Matrix.mul_assoc] using hh
    · have heq : spPullback (h * g)⁻¹ (spPullback g F) = spPullback h⁻¹ F := by
        rw [_root_.mul_inv_rev, ← spPullback_mul, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [heq]; exact hdet

/-- `IsNondegenPoint` is preserved under nonzero scalar multiplication of `F`. -/
theorem isNondegenPoint_scale {F F' : Frame4 K → K} {c : K} (hc : c ≠ 0)
    (h : ∀ L : Frame4 K, IsLagrangian L → F' L = c * F L) {L : Frame4 K} :
    IsNondegenPoint F' L ↔ IsNondegenPoint F L := by
  have hscale_symm : ∀ (g : symplecticGroup (Fin 4) K) (U : Mat4 K), U.IsSymm →
      spPullback g F' (graphFrame U) = c * spPullback g F (graphFrame U) := fun g U hU ↦
    h (g.val * graphFrame U) (isLagrangian_mul_sp g (isLagrangian_graphFrame hU))
  constructor
  · rintro ⟨hL, hFL, g, hg, hdet⟩
    refine ⟨hL, (mul_eq_zero.mp (by rwa [← h L hL])).resolve_left hc, g, hg, ?_⟩
    rw [symbolMat_scale_symm (hscale_symm g⁻¹), Matrix.det_smul, Fintype.card_fin] at hdet
    exact right_ne_zero_of_mul hdet
  · rintro ⟨hL, hFL, g, hg, hdet⟩
    refine ⟨hL, by rw [h L hL, hFL, mul_zero], g, hg, ?_⟩
    rw [symbolMat_scale_symm (hscale_symm g⁻¹), Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero 4 hc) hdet

/-- Full `Sp(8, K)`-invariance of `IsGTIntegrable` (under `SpEquiv`). -/
theorem isGTIntegrable_of_spEquiv {F₁ F₂ : Frame4 K → K}
    (hF₁ : IsPluckerForm F₁) (hF₂ : IsPluckerForm F₂)
    (heq : SpEquiv F₁ F₂) (hgt : IsGTIntegrable F₁) :
    IsGTIntegrable F₂ := by
  rcases heq with ⟨g, c, hc, hrel⟩
  have hrel' : ∀ L : Frame4 K, IsLagrangian L → F₂ L = c⁻¹ * spPullback g F₁ L := fun L hL ↦ by
    have h1 := hrel L hL
    -- hrel says F₁ (g * L) = c * F₂ L, wait! Check SpEquiv definition in Defs.lean!
    -- Wait: SpEquiv F₁ F₂ is ∃ g c, c ≠ 0 ∧ ∀ L, IsLagrangian L → F₁ (g * L) = c * F₂ L
    -- So F₂ L = c⁻¹ * spPullback g F₁ L!
    have := congrArg (c⁻¹ * ·) h1.symm
    simpa [spPullback, ← mul_assoc, inv_mul_cancel₀ hc] using this
  have hc' : c⁻¹ ≠ 0 := inv_ne_zero hc
  refine ⟨hF₂, ?_, ?_⟩
  · obtain ⟨L, hL⟩ := hgt.2.1
    refine ⟨g⁻¹.val * L, (isNondegenPoint_scale hc' hrel').mpr ?_⟩
    rw [isNondegenPoint_spPullback]
    have hg : g.val * (g⁻¹.val * L) = L := by
      have : g.val * g⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel g)
      rw [← Matrix.mul_assoc, this, Matrix.one_mul]
    rwa [hg]
  · intro L hL h hh
    have hL' : IsNondegenPoint F₁ (g.val * L) :=
      (isNondegenPoint_spPullback g).mp ((isNondegenPoint_scale hc' hrel').mp hL)
    have hh' : Matrix.toRows₂ ((h * g⁻¹).val * (g.val * L)) = 0 := by
      have : (h * g⁻¹).val * (g.val * L) = h.val * L := by
        have hg : g⁻¹.val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
        calc (h * g⁻¹).val * (g.val * L) = h.val * (g⁻¹.val * g.val) * L := by
              simp [Matrix.mul_assoc]
          _ = h.val * L := by rw [hg, Matrix.mul_one]
      rw [this]; exact hh
    have hgt1 : PassesGTAt0 (spPullback (h * g⁻¹)⁻¹ F₁) := hgt.2.2 (g.val * L) hL' (h * g⁻¹) hh'
    have heq_pb : spPullback (h * g⁻¹)⁻¹ F₁ = spPullback h⁻¹ (spPullback g F₁) := by
      rw [_root_.mul_inv_rev, inv_inv, spPullback_mul]
    rw [heq_pb] at hgt1
    refine (passesGTAt0_iff_scale_symm ((hF₁.pullback g).pullback h⁻¹) hc' ?_).mpr hgt1
    intro U hU
    exact hrel' (h⁻¹.val * graphFrame U) (isLagrangian_mul_sp h⁻¹ (isLagrangian_graphFrame hU))

/-- **Unconditional GT-integrability criterion:** if `F` is a Plücker form with `L₀ ∈ X^{nd}`,
`PassesGTAt0 F`, and `Stab(F)` acts transitively on `X^{nd}` (every `L ∈ X^{nd}` can be moved
to `L₀` by some `h ∈ InSpStab F`), then `IsGTIntegrable F` holds globally on all of `LG(4, 8)`. -/
theorem isGTIntegrable_of_transitive {F : Frame4 K → K} (hF : IsPluckerForm F)
    (hnd0 : IsNondegenPoint F baseFrame) (hgt0 : PassesGTAt0 F)
    (htrans : ∀ L : Frame4 K, IsNondegenPoint F L →
      ∃ h : symplecticGroup (Fin 4) K, InSpStab F h ∧ Matrix.toRows₂ (h.val * L) = 0) :
    IsGTIntegrable F := by
  refine ⟨hF, ⟨baseFrame, hnd0⟩, fun L hL g hg ↦ ?_⟩
  obtain ⟨h, ⟨c, hc, hstab⟩, hh⟩ := htrans L hL
  rw [passesGTAt0_chart_indep hF hL.1 hL.2.1 hg hh]
  refine (passesGTAt0_iff_scale_symm hF (inv_ne_zero hc) ?_).mpr hgt0
  intro U hU
  have h1 := hstab (h⁻¹.val * graphFrame U) (isLagrangian_mul_sp h⁻¹ (isLagrangian_graphFrame hU))
  have hmul : h.val * (h⁻¹.val * graphFrame U) = graphFrame U := by
    have : h.val * h⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel h)
    rw [← Matrix.mul_assoc, this, Matrix.one_mul]
  rw [hmul] at h1
  have := congrArg (c⁻¹ * ·) h1
  simpa [spPullback, ← mul_assoc, inv_mul_cancel₀ hc] using this.symm

end GlobalInvariance

end Sma4D
