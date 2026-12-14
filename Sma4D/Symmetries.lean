module

public import Sma4D.Defs
public import Sma4D.SpinorCalculus
public import Sma4D.SymplecticCharts
public import Sma4D.GTInvariance
public import Sma4D.Prolongation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit Cone Symmetries and Basepoint Isotropy (Proposition 8.2 & Proposition 7.1)

This module proves:
- **Proposition 8.2 (`prop_8_2_explicit_cone_symmetries`):** the explicit `sp(8, K)` cone
  symmetries `Z_κ` satisfy `Z_κ · F_M = 0` identically in `U`, `κ`, and `M`.
- **Proposition 7.1 (`spEquiv_universalForm_of_gl2Equiv`, `prop_7_1_isotropy`):** spinor-congruence
  covariance `GL2Equiv M M' → SpEquiv (universalForm M) (universalForm M')` and its converse
  for any `g ∈ Stab_{Sp(8, K)}(L₀)`.
-/

namespace Sma4D

open Matrix

/-! ## Closed-form gradients of `universalForm M` -/

section UniversalGrad

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Explicit closed-form `4 × 4` symmetric adjugate matrix `adj4 U` (agrees with `U.adjugate` on `Sym₄`). -/
def adj4 (U : Mat4 K) : Mat4 K :=
  let u00 := U 0 0; let u01 := U 0 1; let u02 := U 0 2; let u03 := U 0 3
  let u11 := U 1 1; let u12 := U 1 2; let u13 := U 1 3
  let u22 := U 2 2; let u23 := U 2 3; let u33 := U 3 3
  let a00 := u11 * u22 * u33 - u11 * u23 ^ 2 - u12 ^ 2 * u33 + 2 * u12 * u13 * u23 - u13 ^ 2 * u22
  let a01 := -(u01 * u22 * u33) + u01 * u23 ^ 2 + u02 * u12 * u33 - u02 * u13 * u23
    - u03 * u12 * u23 + u03 * u13 * u22
  let a02 := u01 * u12 * u33 - u01 * u13 * u23 - u02 * u11 * u33 + u02 * u13 ^ 2
    + u03 * u11 * u23 - u03 * u12 * u13
  let a03 := -(u01 * u12 * u23) + u01 * u13 * u22 + u02 * u11 * u23 - u02 * u12 * u13
    - u03 * u11 * u22 + u03 * u12 ^ 2
  let a11 := u00 * u22 * u33 - u00 * u23 ^ 2 - u02 ^ 2 * u33 + 2 * u02 * u03 * u23 - u03 ^ 2 * u22
  let a12 := -(u00 * u12 * u33) + u00 * u13 * u23 + u01 * u02 * u33 - u01 * u03 * u23
    - u02 * u03 * u13 + u03 ^ 2 * u12
  let a13 := u00 * u12 * u23 - u00 * u13 * u22 - u01 * u02 * u23 + u01 * u03 * u22
    + u02 ^ 2 * u13 - u02 * u03 * u12
  let a22 := u00 * u11 * u33 - u00 * u13 ^ 2 - u01 ^ 2 * u33 + 2 * u01 * u03 * u13 - u03 ^ 2 * u11
  let a23 := -(u00 * u11 * u23) + u00 * u12 * u13 + u01 ^ 2 * u23 - u01 * u02 * u13
    - u01 * u03 * u12 + u02 * u03 * u11
  let a33 := u00 * u11 * u22 - u00 * u12 ^ 2 - u01 ^ 2 * u22 + 2 * u01 * u02 * u12 - u02 ^ 2 * u11
  !![a00, a01, a02, a03; a01, a11, a12, a13; a02, a12, a22, a23; a03, a13, a23, a33]

omit [CharZero K] in
theorem adjugate_eq_adj4 {U : Mat4 K} (hU : U.IsSymm) : U.adjugate = adj4 U := by
  have hu01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
  have hu02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
  have hu03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
  have hu12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
  have hu13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
  have hu23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj4, Matrix.adjugate_apply, Matrix.updateRow_apply, det_fin_four,
      hu01, hu02, hu03, hu12, hu13, hu23] <;> ring

/-- Exact first directional derivative of `universalForm M` splits linearly across its 4 terms. -/
theorem deriv1_universalForm (M : BinaryQuartic K) {U H : Mat4 K} (hU : U.IsSymm) (hH : H.IsSymm) :
    deriv1 (affineEval (universalForm M)) U H =
      (G0 * H).trace + deriv1 (halfWeylForm M) U H
        - (invI M / 4) * deriv1 (e3G0 (K := K)) U H
        - invJ M * deriv1 (Matrix.det : Mat4 K → K) U H := by
  have hev : ∀ t : K, affineEval (universalForm M) (U + t • H) =
      (G0 * (U + t • H)).trace + halfWeylForm M (U + t • H)
        - (invI M / 4) * e3G0 (U + t • H) - invJ M * (U + t • H).det := fun t ↦ by
    rw [affineEval, universalForm_graphFrame M (hU.add (hH.smul t)), universalAffine]
  have hm2 : U - (2 : K) • H = U + (-2 : K) • H := by simp [sub_eq_add_neg]
  have hm1 : U - H = U + (-1 : K) • H := by simp [sub_eq_add_neg]
  have hp1 : U + H = U + (1 : K) • H := by simp
  have hd1_lin : deriv1 (fun V ↦ (G0 * V).trace) U H = (G0 * H).trace := by
    have hp : ∀ t : K, (G0 * (U + t • H)).trace =
        (G0 * U).trace + (G0 * H).trace * t + 0 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 := fun t ↦ by
      rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      ring
    exact deriv1_eq_of_poly4 hp
  rw [← hd1_lin]
  simp only [deriv1, hm2, hm1, hp1, hev]
  ring

/-- `deriv1 (Matrix.det) U H = (U.adjugate * H).trace` for symmetric `U, H`. -/
theorem deriv1_det_symm {U H : Mat4 K} (hU : U.IsSymm) (hH : H.IsSymm) :
    deriv1 (Matrix.det : Mat4 K → K) U H = (U.adjugate * H).trace := by
  rw [adjugate_eq_adj4 hU]
  have hu01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
  have hu02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
  have hu03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
  have hu12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
  have hu13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
  have hu23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
  have hh01 : H 1 0 = H 0 1 := congrFun (congrFun hH 0) 1
  have hh02 : H 2 0 = H 0 2 := congrFun (congrFun hH 0) 2
  have hh03 : H 3 0 = H 0 3 := congrFun (congrFun hH 0) 3
  have hh12 : H 2 1 = H 1 2 := congrFun (congrFun hH 1) 2
  have hh13 : H 3 1 = H 1 3 := congrFun (congrFun hH 1) 3
  have hh23 : H 3 2 = H 2 3 := congrFun (congrFun hH 2) 3
  simp only [deriv1, det_fin_four, adj4, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_four, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
    hu01, hu02, hu03, hu12, hu13, hu23, hh01, hh02, hh03, hh12, hh13, hh23]
  ring

omit [CharZero K] in
/-- Explicit closed-form symmetric gradient matrix for `halfWeylForm M`. -/
def halfWeylGrad (M : BinaryQuartic K) (U : Mat4 K) : Mat4 K :=
  let u00 := U 0 0; let u01 := U 0 1; let u02 := U 0 2; let u03 := U 0 3
  let u11 := U 1 1; let u12 := U 1 2; let u13 := U 1 3
  let u22 := U 2 2; let u23 := U 2 3; let u33 := U 3 3
  !![M 0 * u22 + 2 * M 1 * u23 + M 2 * u33,
     M 1 * u22 + 2 * M 2 * u23 + M 3 * u33,
     -(M 0 * u02) - M 1 * (u03 + u12) - M 2 * u13,
     -(M 1 * u02) - M 2 * (u03 + u12) - M 3 * u13;
     M 1 * u22 + 2 * M 2 * u23 + M 3 * u33,
     M 2 * u22 + 2 * M 3 * u23 + M 4 * u33,
     -(M 1 * u02) - M 2 * (u03 + u12) - M 3 * u13,
     -(M 2 * u02) - M 3 * (u03 + u12) - M 4 * u13;
     -(M 0 * u02) - M 1 * (u03 + u12) - M 2 * u13,
     -(M 1 * u02) - M 2 * (u03 + u12) - M 3 * u13,
     M 0 * u00 + 2 * M 1 * u01 + M 2 * u11,
     M 1 * u00 + 2 * M 2 * u01 + M 3 * u11;
     -(M 1 * u02) - M 2 * (u03 + u12) - M 3 * u13,
     -(M 2 * u02) - M 3 * (u03 + u12) - M 4 * u13,
     M 1 * u00 + 2 * M 2 * u01 + M 3 * u11,
     M 2 * u00 + 2 * M 3 * u01 + M 4 * u11]

omit [CharZero K] in
/-- Explicit closed-form symmetric gradient matrix for `e3G0`. -/
def e3Grad (U : Mat4 K) : Mat4 K :=
  let u00 := U 0 0; let u01 := U 0 1; let u02 := U 0 2; let u03 := U 0 3
  let u11 := U 1 1; let u12 := U 1 2; let u13 := U 1 3
  let u22 := U 2 2; let u23 := U 2 3; let u33 := U 3 3
  let g00 := 2 * u12 * u33 - 2 * u13 * u23
  let g01 := -(u02 * u33) + u03 * u23 - u12 * u23 + u13 * u22
  let g02 := -(u01 * u33) + u03 * u13 + u11 * u23 - u12 * u13
  let g03 := u01 * u23 + u02 * u13 - 2 * u03 * u12 - u11 * u22 + u12 ^ 2
  let g11 := 2 * u02 * u23 - 2 * u03 * u22
  let g12 := u00 * u33 - u01 * u23 - u02 * u13 - u03 ^ 2 + 2 * u03 * u12
  let g13 := -(u00 * u23) + u01 * u22 + u02 * u03 - u02 * u12
  let g22 := 2 * u01 * u13 - 2 * u03 * u11
  let g23 := -(u00 * u13) + u01 * u03 - u01 * u12 + u02 * u11
  let g33 := 2 * u00 * u12 - 2 * u01 * u02
  !![g00, g01, g02, g03; g01, g11, g12, g13; g02, g12, g22, g23; g03, g13, g23, g33]

theorem deriv1_halfWeylForm (M : BinaryQuartic K) {U H : Mat4 K} (hU : U.IsSymm) (hH : H.IsSymm) :
    deriv1 (halfWeylForm M) U H = (halfWeylGrad M U * H).trace := by
  have hu01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
  have hu02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
  have hu03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
  have hu12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
  have hu13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
  have hu23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
  have hh01 : H 1 0 = H 0 1 := congrFun (congrFun hH 0) 1
  have hh02 : H 2 0 = H 0 2 := congrFun (congrFun hH 0) 2
  have hh03 : H 3 0 = H 0 3 := congrFun (congrFun hH 0) 3
  have hh12 : H 2 1 = H 1 2 := congrFun (congrFun hH 1) 2
  have hh13 : H 3 1 = H 1 3 := congrFun (congrFun hH 1) 3
  have hh23 : H 3 2 = H 2 3 := congrFun (congrFun hH 2) 3
  simp only [deriv1, halfWeylForm, halfWeylGrad, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_four, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
    hu02, hu13, hh01, hh02, hh03, hh12, hh13, hh23]
  ring

theorem deriv1_e3G0 {U H : Mat4 K} (hU : U.IsSymm) (hH : H.IsSymm) :
    deriv1 (e3G0 (K := K)) U H = (e3Grad U * H).trace := by
  have hu01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
  have hu02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
  have hu03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
  have hu12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
  have hu13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
  have hu23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
  have hh01 : H 1 0 = H 0 1 := congrFun (congrFun hH 0) 1
  have hh02 : H 2 0 = H 0 2 := congrFun (congrFun hH 0) 2
  have hh03 : H 3 0 = H 0 3 := congrFun (congrFun hH 0) 3
  have hh12 : H 2 1 = H 1 2 := congrFun (congrFun hH 1) 2
  have hh13 : H 3 1 = H 1 3 := congrFun (congrFun hH 1) 3
  have hh23 : H 3 2 = H 2 3 := congrFun (congrFun hH 2) 3
  simp only [deriv1, e3G0_expand, e3Grad, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_four, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
    hu01, hu02, hu03, hu12, hu13, hu23, hh01, hh02, hh03, hh12, hh13, hh23]
  ring

/-- Key trace identity: `(symbolMat (affineEval (universalForm M)) U * H).trace = deriv1 ... U H`
for any symmetric `U, H`. -/
theorem trace_symbolMat_universalForm (M : BinaryQuartic K) {U H : Mat4 K}
    (hU : U.IsSymm) (hH : H.IsSymm) :
    (symbolMat (affineEval (universalForm M)) U * H).trace =
      (G0 * H).trace + (halfWeylGrad M U * H).trace
        - (invI M / 4) * (e3Grad U * H).trace
        - invJ M * (U.adjugate * H).trace := by
  rw [← deriv1_halfWeylForm M hU hH, ← deriv1_e3G0 hU hH, ← deriv1_det_symm hU hH,
    ← deriv1_universalForm M hU hH]
  have hh01 : H 1 0 = H 0 1 := congrFun (congrFun hH 0) 1
  have hh02 : H 2 0 = H 0 2 := congrFun (congrFun hH 0) 2
  have hh03 : H 3 0 = H 0 3 := congrFun (congrFun hH 0) 3
  have hh12 : H 2 1 = H 1 2 := congrFun (congrFun hH 1) 2
  have hh13 : H 3 1 = H 1 3 := congrFun (congrFun hH 1) 3
  have hh23 : H 3 2 = H 2 3 := congrFun (congrFun hH 2) 3
  have hH_decomp : H = ∑ i : Fin 4, ∑ j : Fin 4, H i j • symBasis i j := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_four, symBasis, Matrix.single, hh01, hh02, hh03, hh12, hh13, hh23] <;> ring
  have hd1_add : ∀ A B : Mat4 K, A.IsSymm → B.IsSymm →
      deriv1 (affineEval (universalForm M)) U (A + B) =
        deriv1 (affineEval (universalForm M)) U A + deriv1 (affineEval (universalForm M)) U B := by
    intro A B hA hB
    rw [deriv1_universalForm M hU (hA.add hB), deriv1_universalForm M hU hA,
      deriv1_universalForm M hU hB, deriv1_halfWeylForm M hU (hA.add hB),
      deriv1_halfWeylForm M hU hA, deriv1_halfWeylForm M hU hB,
      deriv1_e3G0 hU (hA.add hB), deriv1_e3G0 hU hA, deriv1_e3G0 hU hB,
      deriv1_det_symm hU (hA.add hB), deriv1_det_symm hU hA, deriv1_det_symm hU hB,
      Matrix.mul_add, Matrix.trace_add, Matrix.mul_add, Matrix.trace_add,
      Matrix.mul_add, Matrix.trace_add, Matrix.mul_add, Matrix.trace_add]
    ring
  have hd1_smul : ∀ (c : K) (A : Mat4 K), A.IsSymm →
      deriv1 (affineEval (universalForm M)) U (c • A) =
        c * deriv1 (affineEval (universalForm M)) U A := by
    intro c A hA
    rw [deriv1_universalForm M hU (hA.smul c), deriv1_universalForm M hU hA,
      deriv1_halfWeylForm M hU (hA.smul c), deriv1_halfWeylForm M hU hA,
      deriv1_e3G0 hU (hA.smul c), deriv1_e3G0 hU hA,
      deriv1_det_symm hU (hA.smul c), deriv1_det_symm hU hA,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul]
    simp only [smul_eq_mul]; ring
  have hsym_sum : deriv1 (affineEval (universalForm M)) U H =
      ∑ i : Fin 4, ∑ j : Fin 4, H i j * deriv1 (affineEval (universalForm M)) U (symBasis i j) := by
    conv_lhs => rw [hH_decomp]
    have hrow : ∀ i : Fin 4, (∑ j : Fin 4, H i j • symBasis i j).IsSymm := fun i ↦ by
      simp only [Fin.sum_univ_four]
      exact ((((symBasis_isSymm (K := K) i 0).smul _).add
        ((symBasis_isSymm (K := K) i 1).smul _)).add
        ((symBasis_isSymm (K := K) i 2).smul _)).add ((symBasis_isSymm (K := K) i 3).smul _)
    simp only [Fin.sum_univ_four] at hrow ⊢
    rw [hd1_add _ _ (((hrow 0).add (hrow 1)).add (hrow 2)) (hrow 3),
      hd1_add _ _ ((hrow 0).add (hrow 1)) (hrow 2), hd1_add _ _ (hrow 0) (hrow 1)]
    have hrow_ev : ∀ i : Fin 4,
        deriv1 (affineEval (universalForm M)) U
          (H i 0 • symBasis i 0 + H i 1 • symBasis i 1 +
            H i 2 • symBasis i 2 + H i 3 • symBasis i 3) =
        H i 0 * deriv1 (affineEval (universalForm M)) U (symBasis i 0) +
        H i 1 * deriv1 (affineEval (universalForm M)) U (symBasis i 1) +
        H i 2 * deriv1 (affineEval (universalForm M)) U (symBasis i 2) +
        H i 3 * deriv1 (affineEval (universalForm M)) U (symBasis i 3) := fun i ↦ by
      rw [hd1_add _ _ ((((symBasis_isSymm (K := K) i 0).smul _).add
            ((symBasis_isSymm (K := K) i 1).smul _)).add
            ((symBasis_isSymm (K := K) i 2).smul _)) ((symBasis_isSymm (K := K) i 3).smul _),
        hd1_add _ _ (((symBasis_isSymm (K := K) i 0).smul _).add
            ((symBasis_isSymm (K := K) i 1).smul _))
          ((symBasis_isSymm (K := K) i 2).smul _),
        hd1_add _ _ ((symBasis_isSymm (K := K) i 0).smul _) ((symBasis_isSymm (K := K) i 1).smul _),
        hd1_smul _ _ (symBasis_isSymm (K := K) i 0), hd1_smul _ _ (symBasis_isSymm (K := K) i 1),
        hd1_smul _ _ (symBasis_isSymm (K := K) i 2), hd1_smul _ _ (symBasis_isSymm (K := K) i 3)]
    rw [hrow_ev 0, hrow_ev 1, hrow_ev 2, hrow_ev 3]
  rw [hsym_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, symbolMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hs : H j i = H i j := congrFun (congrFun hH i) j
  rw [hs]; ring

/-- Closed-form polynomial evaluation of `sp8LieAct Z (universalForm M) U` (zero finite diffs!). -/
theorem sp8LieAct_universalForm_eq (Z : Sp8Lie K) (M : BinaryQuartic K) {U : Mat4 K}
    (hU : U.IsSymm) :
    let H := Z.gamma - Z.alpha.transpose * U - U * Z.alpha - U * Z.beta * U
    sp8LieAct Z (universalForm M) U =
      (G0 * H).trace + (halfWeylGrad M U * H).trace
        - (invI M / 4) * (e3Grad U * H).trace
        - invJ M * (U.adjugate * H).trace
        + (Z.alpha.trace + (Z.beta * U).trace) * universalAffine M U := by
  intro H
  have hH : H.IsSymm := by
    show H.transpose = H
    simp only [H, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Z.gamma_symm.eq, Z.beta_symm.eq, hU.eq, Matrix.mul_assoc]
    abel
  simp only [sp8LieAct]
  rw [trace_symbolMat_universalForm M hU hH, affineEval, universalForm_graphFrame M hU]

end UniversalGrad

/-! ## Proposition 8.2: Explicit cone symmetries `Z_κ · F_M = 0` -/

section Prop82

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem sp8LieAct_add (X Y : Sp8Lie K) (F : Frame4 K → K) (U : Mat4 K) :
    sp8LieAct (X + Y) F U = sp8LieAct X F U + sp8LieAct Y F U := by
  simp only [sp8LieAct]
  change (symbolMat (affineEval F) U *
      ((X.gamma + Y.gamma) - (X.alpha + Y.alpha).transpose * U - U * (X.alpha + Y.alpha)
        - U * (X.beta + Y.beta) * U)).trace
    + ((X.alpha + Y.alpha).trace + ((X.beta + Y.beta) * U).trace) * affineEval F U = _
  have hmat :
      (X.gamma + Y.gamma) - (X.alpha + Y.alpha).transpose * U - U * (X.alpha + Y.alpha)
        - U * (X.beta + Y.beta) * U =
      (X.gamma - X.alpha.transpose * U - U * X.alpha - U * X.beta * U) +
      (Y.gamma - Y.alpha.transpose * U - U * Y.alpha - U * Y.beta * U) := by
    rw [Matrix.transpose_add, add_mul, mul_add, mul_add, add_mul]; abel
  have hbu : ((X.beta + Y.beta) * U).trace = (X.beta * U).trace + (Y.beta * U).trace := by
    rw [Matrix.add_mul, trace_add]
  rw [hmat, mul_add, trace_add, trace_add, hbu]
  ring

omit [CharZero K] in
theorem sp8LieAct_smul (c : K) (X : Sp8Lie K) (F : Frame4 K → K) (U : Mat4 K) :
    sp8LieAct (c • X) F U = c * sp8LieAct X F U := by
  simp only [sp8LieAct]
  change (symbolMat (affineEval F) U *
      ((c • X.gamma) - (c • X.alpha).transpose * U - U * (c • X.alpha)
        - U * (c • X.beta) * U)).trace
    + ((c • X.alpha).trace + ((c • X.beta) * U).trace) * affineEval F U = _
  have hmat :
      (c • X.gamma) - (c • X.alpha).transpose * U - U * (c • X.alpha)
        - U * (c • X.beta) * U =
      c • (X.gamma - X.alpha.transpose * U - U * X.alpha - U * X.beta * U) := by
    rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      smul_sub, smul_sub, smul_sub]
  rw [hmat, mul_smul_comm, trace_smul, trace_smul, smul_mul_assoc, trace_smul]
  simp only [smul_eq_mul]
  ring

omit [Field K] [CharZero K] in private lemma vec4_eval0 (a b c d : K) : (![a, b, c, d] : Fin 4 → K) 0 = a := rfl
omit [Field K] [CharZero K] in private lemma vec4_eval1 (a b c d : K) : (![a, b, c, d] : Fin 4 → K) 1 = b := rfl
omit [Field K] [CharZero K] in private lemma vec4_eval2 (a b c d : K) : (![a, b, c, d] : Fin 4 → K) 2 = c := rfl
omit [Field K] [CharZero K] in private lemma vec4_eval3 (a b c d : K) : (![a, b, c, d] : Fin 4 → K) 3 = d := rfl
omit [Field K] [CharZero K] in private lemma mat4_eval0 (r0 r1 r2 r3 : Fin 4 → K) :
    (Matrix.of ![r0, r1, r2, r3] : Mat4 K) 0 = r0 := rfl
omit [Field K] [CharZero K] in private lemma mat4_eval1 (r0 r1 r2 r3 : Fin 4 → K) :
    (Matrix.of ![r0, r1, r2, r3] : Mat4 K) 1 = r1 := rfl
omit [Field K] [CharZero K] in private lemma mat4_eval2 (r0 r1 r2 r3 : Fin 4 → K) :
    (Matrix.of ![r0, r1, r2, r3] : Mat4 K) 2 = r2 := rfl
omit [Field K] [CharZero K] in private lemma mat4_eval3 (r0 r1 r2 r3 : Fin 4 → K) :
    (Matrix.of ![r0, r1, r2, r3] : Mat4 K) 3 = r3 := rfl
omit [Field K] [CharZero K] in private lemma vec2_eval0 (a b : K) : (![a, b] : Fin 2 → K) 0 = a := rfl
omit [Field K] [CharZero K] in private lemma vec2_eval1 (a b : K) : (![a, b] : Fin 2 → K) 1 = b := rfl
omit [Field K] [CharZero K] in private lemma mat2_eval0 (r0 r1 : Fin 2 → K) : (Matrix.of ![r0, r1] : Mat2 K) 0 = r0 := rfl
omit [Field K] [CharZero K] in private lemma mat2_eval1 (r0 r1 : Fin 2 → K) : (Matrix.of ![r0, r1] : Mat2 K) 1 = r1 := rfl

/-- Degree-by-degree vanishing of `Z_κ · F_M` (instant: single-degree polynomial checks). -/
private theorem prop_8_2_deg012 (M : BinaryQuartic K) (κ : Mat2 K) (hκ : κ.IsSymm)
    {U : Mat4 K} (hU : U.IsSymm) :
    let Z := coneSymmetry M κ hκ
    (G0 * Z.gamma).trace = 0 ∧
    (G0 * (-(Z.alpha.transpose * U) - U * Z.alpha)).trace
      + (halfWeylGrad M U * Z.gamma).trace + Z.alpha.trace * (G0 * U).trace = 0 ∧
    (G0 * (-(U * Z.beta * U))).trace
      + (halfWeylGrad M U * (-(Z.alpha.transpose * U) - U * Z.alpha)).trace
      - (invI M / 4) * (e3Grad U * Z.gamma).trace
      + Z.alpha.trace * halfWeylForm M U
      + (Z.beta * U).trace * (G0 * U).trace = 0 := by
  have hk01 : κ 1 0 = κ 0 1 := congrFun (congrFun hκ 0) 1
  have hu01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
  have hu02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
  have hu03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
  have hu12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
  have hu13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
  have hu23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
  have hZa : (coneSymmetry M κ hκ).alpha =
      !![0, 0, 0, 0;
         0, 0, 0, 0;
         NMat M κ 0 0, NMat M κ 1 0, 0, 0;
         NMat M κ 0 1, NMat M κ 1 1, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hZb : (coneSymmetry M κ hκ).beta =
      !![0, 0, 0, 0;
         0, 0, 0, 0;
         0, 0, (sigmaMat M κ).adjugate 0 0, (sigmaMat M κ).adjugate 0 1;
         0, 0, (sigmaMat M κ).adjugate 1 0, (sigmaMat M κ).adjugate 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hZg : (coneSymmetry M κ hκ).gamma =
      !![κ 0 0, κ 0 1, 0, 0;
         κ 1 0, κ 1 1, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [coneSymmetry, conePoint, block4, G0_trace_mul]
  · rw [hZa, hZg]
    simp only [NMat, eps2, mMat, halfWeylGrad, G0,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, Fin.sum_univ_two,
      mat4_eval0, mat4_eval1, mat4_eval2, mat4_eval3,
      vec4_eval0, vec4_eval1, vec4_eval2, vec4_eval3,
      mat2_eval0, mat2_eval1, vec2_eval0, vec2_eval1,
      hk01, hu01, hu02, hu03, hu12, hu13, hu23]
    ring
  · rw [hZa, hZb, hZg]
    simp only [sigmaMat, MhatOp, mMat, NMat, eps2,
      halfWeylForm, halfWeylGrad, e3Grad, invI, G0, Matrix.adjugate_fin_two,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, Fin.sum_univ_two,
      mat4_eval0, mat4_eval1, mat4_eval2, mat4_eval3,
      vec4_eval0, vec4_eval1, vec4_eval2, vec4_eval3,
      mat2_eval0, mat2_eval1, vec2_eval0, vec2_eval1,
      hk01, hu01, hu02, hu03, hu12, hu13, hu23]
    ring

private theorem prop_8_2_deg3 (M : BinaryQuartic K) (κ : Mat2 K) (hκ : κ.IsSymm)
    {U : Mat4 K} (hU : U.IsSymm) :
    let Z := coneSymmetry M κ hκ
    (halfWeylGrad M U * (-(U * Z.beta * U))).trace
      - (invI M / 4) * (e3Grad U * (-(Z.alpha.transpose * U) - U * Z.alpha)).trace
      - invJ M * (adj4 U * Z.gamma).trace
      - Z.alpha.trace * ((invI M / 4) * e3G0 U)
      + (Z.beta * U).trace * halfWeylForm M U = 0 := by
  have hk01 : κ 1 0 = κ 0 1 := congrFun (congrFun hκ 0) 1
  have hu01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
  have hu02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
  have hu03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
  have hu12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
  have hu13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
  have hu23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
  set n00 := NMat M κ 0 0; set n01 := NMat M κ 0 1
  set n10 := NMat M κ 1 0; set n11 := NMat M κ 1 1
  set s00 := (sigmaMat M κ).adjugate 0 0; set s01 := (sigmaMat M κ).adjugate 0 1
  set s10 := (sigmaMat M κ).adjugate 1 0; set s11 := (sigmaMat M κ).adjugate 1 1
  have hZa : (coneSymmetry M κ hκ).alpha =
      !![0, 0, 0, 0; 0, 0, 0, 0; n00, n10, 0, 0; n01, n11, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hZb : (coneSymmetry M κ hκ).beta =
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, s00, s01; 0, 0, s10, s11] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hZg : (coneSymmetry M κ hκ).gamma =
      !![κ 0 0, κ 0 1, 0, 0; κ 0 1, κ 1 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coneSymmetry, conePoint, block4, hk01]
  dsimp only
  rw [hZa, hZb, hZg]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.neg_apply, Fin.sum_univ_four,
    mat4_eval0, mat4_eval1, mat4_eval2, mat4_eval3,
    vec4_eval0, vec4_eval1, vec4_eval2, vec4_eval3,
    zero_mul, mul_zero, zero_add, add_zero, sub_zero]
  simp only [halfWeylForm, halfWeylGrad, e3Grad, adj4,
    mat4_eval0, mat4_eval1, mat4_eval2, mat4_eval3,
    vec4_eval0, vec4_eval1, vec4_eval2, vec4_eval3,
    hu02, hu03, hu12, hu13, hu23]
  simp only [n00, n01, n10, n11, s00, s01, s10, s11, NMat, eps2, sigmaMat, MhatOp, mMat,
    invI, invJ, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.sum_univ_two, mat2_eval0, mat2_eval1, vec2_eval0, vec2_eval1, hk01]
  ring

private theorem prop_8_2_deg4 (M : BinaryQuartic K) (κ : Mat2 K) (hκ : κ.IsSymm)
    {U : Mat4 K} (hU : U.IsSymm) :
    let Z := coneSymmetry M κ hκ;
    (-(invI M / 4) * (e3Grad U * (-(U * Z.beta * U))).trace
      - invJ M * (adj4 U * (-(Z.alpha.transpose * U) - U * Z.alpha)).trace
      - Z.alpha.trace * (invJ M * U.det)
      - (Z.beta * U).trace * ((invI M / 4) * e3G0 U) = 0) := by
  have hk01 : κ 1 0 = κ 0 1 := congrFun (congrFun hκ 0) 1
  have hu01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
  have hu02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
  have hu03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
  have hu12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
  have hu13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
  have hu23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
  set n00 := NMat M κ 0 0; set n01 := NMat M κ 0 1
  set n10 := NMat M κ 1 0; set n11 := NMat M κ 1 1
  set s00 := (sigmaMat M κ).adjugate 0 0; set s01 := (sigmaMat M κ).adjugate 0 1
  set s10 := (sigmaMat M κ).adjugate 1 0; set s11 := (sigmaMat M κ).adjugate 1 1
  have hZa : (coneSymmetry M κ hκ).alpha =
      !![0, 0, 0, 0; 0, 0, 0, 0; n00, n10, 0, 0; n01, n11, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hZb : (coneSymmetry M κ hκ).beta =
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, s00, s01; 0, 0, s10, s11] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  dsimp only
  rw [hZa, hZb]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.neg_apply, Fin.sum_univ_four,
    mat4_eval0, mat4_eval1, mat4_eval2, mat4_eval3,
    vec4_eval0, vec4_eval1, vec4_eval2, vec4_eval3,
    zero_mul, mul_zero, zero_add, add_zero, sub_zero]
  simp only [e3Grad, e3G0_expand, adj4,
    mat4_eval0, mat4_eval1, mat4_eval2, mat4_eval3,
    vec4_eval0, vec4_eval1, vec4_eval2, vec4_eval3,
    hu01, hu02, hu03, hu12, hu13, hu23]
  simp only [n00, n01, n10, n11, s00, s01, s10, s11, NMat, eps2, sigmaMat, MhatOp, mMat,
    invI, invJ, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.sum_univ_two, mat2_eval0, mat2_eval1, vec2_eval0, vec2_eval1, hk01]
  ring

/-- **Proposition 8.2 (Explicit cone symmetries):** `Z_κ · F_M = 0` identically in `U`, `κ`, `M`. -/
theorem prop_8_2_explicit_cone_symmetries (M : BinaryQuartic K) (κ : Mat2 K) (hκ : κ.IsSymm)
    (U : Mat4 K) (hU : U.IsSymm) :
    sp8LieAct (coneSymmetry M κ hκ) (universalForm M) U = 0 := by
  set Z := coneSymmetry M κ hκ
  rw [sp8LieAct_universalForm_eq Z M hU]
  have hHsplit : Z.gamma - Z.alpha.transpose * U - U * Z.alpha - U * Z.beta * U =
      Z.gamma + (-(Z.alpha.transpose * U) - U * Z.alpha) + (-(U * Z.beta * U)) := by abel
  have hdeg5 : -invJ M * (U.adjugate * (-(U * Z.beta * U))).trace
      - (Z.beta * U).trace * (invJ M * U.det) = 0 := by
    have htr : (U.adjugate * (U * Z.beta * U)).trace = (Z.beta * U).trace * U.det := by
      calc (U.adjugate * (U * Z.beta * U)).trace
          = ((U.adjugate * U) * (Z.beta * U)).trace := by simp only [Matrix.mul_assoc]
        _ = ((U.det • (1 : Mat4 K)) * (Z.beta * U)).trace := by rw [Matrix.adjugate_mul]
        _ = (Z.beta * U).trace * U.det := by
              rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, mul_comm]
    rw [Matrix.mul_neg, Matrix.trace_neg, htr]; ring
  have ⟨hd0, hd1, hd2⟩ := prop_8_2_deg012 M κ hκ hU
  have hd3 := prop_8_2_deg3 M κ hκ hU
  have hd4 := prop_8_2_deg4 M κ hκ hU
  rw [hHsplit]
  simp only [universalAffine, Matrix.mul_add, Matrix.trace_add]
  rw [adjugate_eq_adj4 hU] at hdeg5 ⊢
  linear_combination hd0 + hd1 + hd2 + hd3 + hd4 + hdeg5

theorem coneSymmetry_mem_lieStabSp8 (M : BinaryQuartic K) (κ : Mat2 K) (hκ : κ.IsSymm) :
    coneSymmetry M κ hκ ∈ lieStabSp8 (universalForm M) :=
  ⟨0, fun U hU ↦ by rw [prop_8_2_explicit_cone_symmetries M κ hκ U hU, zero_mul]⟩

end Prop82

/-! ## Spinor Kronecker product and Proposition 7.1 (Isotropy) -/

section Isotropy

variable {K : Type*} [Field K]

/-- Kronecker product `A ⊗ B` in the spinor basis `(0,0), (0,1), (1,0), (1,1)`. -/
def kron2 (A B : Mat2 K) : Mat4 K :=
  !![A 0 0 * B 0 0, A 0 0 * B 0 1, A 0 1 * B 0 0, A 0 1 * B 0 1;
     A 0 0 * B 1 0, A 0 0 * B 1 1, A 0 1 * B 1 0, A 0 1 * B 1 1;
     A 1 0 * B 0 0, A 1 0 * B 0 1, A 1 1 * B 0 0, A 1 1 * B 0 1;
     A 1 0 * B 1 0, A 1 0 * B 1 1, A 1 1 * B 1 0, A 1 1 * B 1 1]

theorem kron2_transpose (A B : Mat2 K) : (kron2 A B).transpose = kron2 A.transpose B.transpose := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kron2]

theorem kron2_mul (A₁ A₂ B₁ B₂ : Mat2 K) :
    kron2 A₁ B₁ * kron2 A₂ B₂ = kron2 (A₁ * A₂) (B₁ * B₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kron2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

theorem kron2_det (A B : Mat2 K) : (kron2 A B).det = A.det ^ 2 * B.det ^ 2 := by
  simp only [kron2, det_fin_four, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

theorem kron2_G0 (A B : Mat2 K) :
    (kron2 A B).transpose * G0 * kron2 A B = (A.det * B.det) • G0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kron2, G0, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem kron2_inv (A B : Mat2 K) (hA : IsUnit A.det) (hB : IsUnit B.det) :
    (kron2 A B)⁻¹ = kron2 A⁻¹ B⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [kron2_mul, Matrix.mul_nonsing_inv A hA, Matrix.mul_nonsing_inv B hB]
  ext i j; fin_cases i <;> fin_cases j <;> simp [kron2]

/-- Covariance of `halfWeylForm M` under spinor congruence `U ↦ (A_S ⊗ B)ᵀ U (A_S ⊗ B)`. -/
theorem halfWeylForm_kron2 (M : BinaryQuartic K) (A_S B : Mat2 K) {U : Mat4 K} (hU : U.IsSymm) :
    halfWeylForm M ((kron2 A_S B).transpose * U * kron2 A_S B) =
      A_S.det ^ 2 * halfWeylForm (quarticComp B.transpose M) U := by
  have hu01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
  have hu02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
  have hu03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
  have hu12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
  have hu13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
  have hu23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
  have h1 : ∀ (V : Mat4 K), V.IsSymm →
      halfWeylForm M ((kron2 A_S 1).transpose * V * kron2 A_S 1) = A_S.det ^ 2 * halfWeylForm M V := by
    intro V hV
    have hv01 : V 1 0 = V 0 1 := congrFun (congrFun hV 0) 1
    have hv02 : V 2 0 = V 0 2 := congrFun (congrFun hV 0) 2
    have hv03 : V 3 0 = V 0 3 := congrFun (congrFun hV 0) 3
    have hv12 : V 2 1 = V 1 2 := congrFun (congrFun hV 1) 2
    have hv13 : V 3 1 = V 1 3 := congrFun (congrFun hV 1) 3
    have hv23 : V 3 2 = V 2 3 := congrFun (congrFun hV 2) 3
    simp only [halfWeylForm, kron2, Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Matrix.one_apply, ite_true, ite_false, Fin.reduceEq,
      hv01, hv02, hv03, hv12, hv13, hv23]
    ring
  have h2 : halfWeylForm M ((kron2 1 B).transpose * U * kron2 1 B) =
      halfWeylForm (quarticComp B.transpose M) U := by
    simp only [halfWeylForm, kron2, quarticComp, quarticPolar_expand, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Matrix.one_apply, ite_true, ite_false,
      Fin.reduceEq, hu01, hu02, hu03, hu12, hu13, hu23]
    ring
  have hU' : ((kron2 1 B).transpose * U * kron2 1 B).IsSymm := by
    show ((kron2 1 B).transpose * U * kron2 1 B).transpose = _
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hU.eq, Matrix.mul_assoc]
  have hsplit : kron2 A_S B = kron2 1 B * kron2 A_S 1 := by rw [kron2_mul, Matrix.one_mul, Matrix.mul_one]
  have hmul : (kron2 A_S B).transpose * U * kron2 A_S B =
      (kron2 A_S 1).transpose * ((kron2 1 B).transpose * U * kron2 1 B) * kron2 A_S 1 := by
    rw [hsplit, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hmul, h1 _ hU', h2]

theorem invI_quarticComp (B : Mat2 K) (M : BinaryQuartic K) :
    invI (quarticComp B M) = B.det ^ 4 * invI M := by
  simp [invI, quarticComp, quarticPolar_expand, Matrix.det_fin_two]
  ring

theorem invJ_quarticComp (B : Mat2 K) (M : BinaryQuartic K) :
    invJ (quarticComp B M) = B.det ^ 6 * invJ M := by
  simp [invJ, quarticComp, quarticPolar_expand, Matrix.det_fin_two]
  ring

theorem e3G0_kron2 (A_S B : Mat2 K) (U : Mat4 K) :
    e3G0 ((kron2 A_S B).transpose * U * kron2 A_S B) =
      A_S.det ^ 3 * B.det ^ 3 * e3G0 U := by
  set P := kron2 A_S B
  have hsplit : P = kron2 1 B * kron2 A_S 1 := by rw [kron2_mul, Matrix.one_mul, Matrix.mul_one]
  have hadj : (P.transpose * U * P).adjugate =
      P.adjugate * U.adjugate * P.transpose.adjugate := by
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, Matrix.mul_assoc]
  have hQ_adj_G0 : P.transpose.adjugate * G0 * P.adjugate = (A_S.det * B.det) ^ 3 • G0 := by
    have h1 : (kron2 A_S 1).transpose.adjugate * G0 * (kron2 A_S 1).adjugate =
        A_S.det ^ 3 • G0 := by
      have hadjA : (kron2 A_S 1).adjugate = A_S.det • kron2 A_S.adjugate 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [kron2, Matrix.adjugate_apply, Matrix.updateRow_apply, det_fin_four,
            Matrix.det_fin_two] <;> ring
      have hT : kron2 A_S.adjugate.transpose (1 : Mat2 K) = (kron2 A_S.adjugate 1).transpose := by
        rw [kron2_transpose, Matrix.transpose_one]
      rw [← Matrix.adjugate_transpose, hadjA, Matrix.transpose_smul, kron2_transpose,
        Matrix.transpose_one]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (kron2 A_S.adjugate.transpose 1), hT,
        show (kron2 A_S.adjugate 1).transpose * G0 * kron2 A_S.adjugate 1 =
          (A_S.adjugate.det * (1 : Mat2 K).det) • G0 from kron2_G0 A_S.adjugate 1]
      rw [Matrix.det_adjugate, Matrix.det_one, mul_one, smul_smul, smul_smul]
      congr 1; simp [Fintype.card_fin]; ring
    have h2 : (kron2 1 B).transpose.adjugate * G0 * (kron2 1 B).adjugate =
        B.det ^ 3 • G0 := by
      have hadjB : (kron2 1 B).adjugate = B.det • kron2 1 B.adjugate := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [kron2, Matrix.adjugate_apply, Matrix.updateRow_apply, det_fin_four,
            Matrix.det_fin_two] <;> ring
      have hT : kron2 (1 : Mat2 K) B.adjugate.transpose = (kron2 1 B.adjugate).transpose := by
        rw [kron2_transpose, Matrix.transpose_one]
      rw [← Matrix.adjugate_transpose, hadjB, Matrix.transpose_smul, kron2_transpose,
        Matrix.transpose_one]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (kron2 1 B.adjugate.transpose), hT,
        show (kron2 1 B.adjugate).transpose * G0 * kron2 1 B.adjugate =
          ((1 : Mat2 K).det * B.adjugate.det) • G0 from kron2_G0 1 B.adjugate]
      rw [Matrix.det_adjugate, Matrix.det_one, one_mul, smul_smul, smul_smul]
      congr 1; simp [Fintype.card_fin]; ring
    rw [hsplit, Matrix.transpose_mul, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
    calc (kron2 1 B).transpose.adjugate * (kron2 A_S 1).transpose.adjugate * G0 *
            ((kron2 A_S 1).adjugate * (kron2 1 B).adjugate)
        = (kron2 1 B).transpose.adjugate *
            ((kron2 A_S 1).transpose.adjugate * G0 * (kron2 A_S 1).adjugate) *
            (kron2 1 B).adjugate := by simp only [Matrix.mul_assoc]
      _ = A_S.det ^ 3 • ((kron2 1 B).transpose.adjugate * G0 * (kron2 1 B).adjugate) := by
            rw [h1]; simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = (A_S.det * B.det) ^ 3 • G0 := by rw [h2, smul_smul]; congr 1; ring
  simp only [e3G0]
  rw [hadj]
  calc (G0 * (P.adjugate * U.adjugate * P.transpose.adjugate)).trace
      = ((G0 * P.adjugate * U.adjugate) * P.transpose.adjugate).trace := by
          simp only [Matrix.mul_assoc]
    _ = (P.transpose.adjugate * (G0 * P.adjugate * U.adjugate)).trace := Matrix.trace_mul_comm _ _
    _ = ((P.transpose.adjugate * G0 * P.adjugate) * U.adjugate).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((A_S.det * B.det) ^ 3 • G0 * U.adjugate).trace := by rw [hQ_adj_G0]
    _ = A_S.det ^ 3 * B.det ^ 3 * (G0 * U.adjugate).trace := by
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring

/-- **Proposition 7.1(i) (Forward spinor covariance):** For any `A_S, B : Mat2 K` with
`A_S.det = B.det`, `A = A_S ⊗ B` transforms `universalAffine M` into `universalAffine (M ∘ Bᵀ)`. -/
theorem universalAffine_kron2 (M : BinaryQuartic K) (A_S B : Mat2 K)
    (hdet : A_S.det = B.det) {U : Mat4 K} (hU : U.IsSymm) :
    universalAffine M ((kron2 A_S B).transpose * U * kron2 A_S B) =
      B.det ^ 2 * universalAffine (quarticComp B.transpose M) U := by
  simp only [universalAffine]
  have htr : (G0 * ((kron2 A_S B).transpose * U * kron2 A_S B)).trace =
      B.det ^ 2 * (G0 * U).trace := by
    have hT : kron2 A_S B = (kron2 A_S.transpose B.transpose).transpose := by
      rw [kron2_transpose, Matrix.transpose_transpose, Matrix.transpose_transpose]
    calc (G0 * ((kron2 A_S B).transpose * U * kron2 A_S B)).trace
        = ((G0 * (kron2 A_S B).transpose * U) * kron2 A_S B).trace := by
            simp only [Matrix.mul_assoc]
      _ = (kron2 A_S B * (G0 * (kron2 A_S B).transpose * U)).trace := Matrix.trace_mul_comm _ _
      _ = ((kron2 A_S B * G0 * (kron2 A_S B).transpose) * U).trace := by
            simp only [Matrix.mul_assoc]
      _ = (((kron2 A_S.transpose B.transpose).transpose * G0 * kron2 A_S.transpose B.transpose) * U).trace := by
            rw [← hT, kron2_transpose]
      _ = ((A_S.transpose.det * B.transpose.det) • G0 * U).trace := by rw [kron2_G0]
      _ = B.det ^ 2 * (G0 * U).trace := by
            rw [Matrix.det_transpose, Matrix.det_transpose, hdet, Matrix.smul_mul,
              Matrix.trace_smul, smul_eq_mul]; ring
  rw [htr, halfWeylForm_kron2 M A_S B hU, e3G0_kron2 A_S B U,
    invI_quarticComp B.transpose M, invJ_quarticComp B.transpose M,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, kron2_det,
    Matrix.det_transpose, hdet]
  ring

/-- `GL₂(K)`-equivalent binary quartics yield `Sp(8, K)`-equivalent `universalForm`s. -/
theorem spEquiv_universalForm_of_gl2Equiv [CharZero K] {M M' : BinaryQuartic K}
    (h : GL2Equiv M M') :
    SpEquiv (universalForm M) (universalForm M') := by
  rcases h with ⟨g, hg, rfl⟩
  let B : Mat2 K := g.transpose
  have hBdet : B.det ≠ 0 := by rw [Matrix.det_transpose]; exact hg.ne_zero
  let A_S : Mat2 K := !![B.det, 0; 0, 1]
  have hASdet : A_S.det = B.det := by simp [A_S, Matrix.det_fin_two]
  let P : Mat4 K := kron2 A_S B
  have hPdet : IsUnit P.det := by
    rw [kron2_det, hASdet]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hBdet) (pow_ne_zero 2 hBdet))
  let Q : Mat4 K := P⁻¹
  have hQdet : IsUnit Q.det := by
    have h1 : P.det * P⁻¹.det = 1 := by
      rw [← Matrix.det_mul, Matrix.mul_nonsing_inv P hPdet, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one h1)
  have hQinv : Q⁻¹ = P := by
    apply Matrix.inv_eq_right_inv
    exact Matrix.nonsing_inv_mul P hPdet
  refine ⟨gCongr Q hQdet, Q.det * B.det ^ 2,
    mul_ne_zero hQdet.ne_zero (pow_ne_zero 2 hBdet), ?_⟩
  have hF1 : IsPluckerForm (spPullback (gCongr Q hQdet) (universalForm M)) :=
    (isPluckerForm_universalForm M).pullback _
  have hF2 : IsPluckerForm (fun L ↦ (Q.det * B.det ^ 2) * universalForm (quarticComp g M) L) :=
    (isPluckerForm_universalForm (quarticComp g M)).smul _
  intro L hL
  exact IsPluckerForm.eq_on_lagrangian_of_eq_on_symm hF1 hF2 (fun U hU ↦ by
    rw [spPullback_gCongr_graphFrame (isPluckerForm_universalForm M) Q hQdet U, hQinv]
    have hUsym' : (P.transpose * U * P).IsSymm := by
      show (P.transpose * U * P).transpose = P.transpose * U * P
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hU.eq, Matrix.mul_assoc]
    rw [universalForm_graphFrame M hUsym', universalAffine_kron2 M A_S B hASdet hU,
      show B.transpose = g from Matrix.transpose_transpose g,
      universalForm_graphFrame (quarticComp g M) hU]
    ring) L hL

/-- Factorization of conformal maps of `G₀` (`Aᵀ G₀ A = c • G₀`, `c ≠ 0`):
every conformal map of `G₀` is of the form `kron2 A_S B` or `tauSwap * kron2 A_S B`. -/
theorem conformal_G0_factorization [CharZero K] {A : Mat4 K} {c : K} (hc : c ≠ 0)
    (hA : A.transpose * G0 * A = c • G0) :
    ∃ (A_S B : Mat2 K), A_S.det ≠ 0 ∧ B.det ≠ 0 ∧
      (A = kron2 A_S B ∨ A = tauSwap * kron2 A_S B) := by
  have hdot : ∀ u v : Vec4 K, gDot G0 (A.mulVec u) (A.mulVec v) = c * gDot G0 u v := fun u v ↦ by
    have h1 : gDot G0 (A.mulVec u) (A.mulVec v) = gDot (A.transpose * G0 * A) u v := by
      simp only [gDot, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four]
      ring
    rw [h1, hA]
    simp only [gDot, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  let v00 := A.mulVec (spinVec ![1, 0] ![1, 0])
  let v01 := A.mulVec (spinVec ![1, 0] ![0, 1])
  let v10 := A.mulVec (spinVec ![0, 1] ![1, 0])
  let v11 := A.mulVec (spinVec ![0, 1] ![0, 1])
  obtain ⟨p0, p0', hp00⟩ := (gDot_G0_self_eq_zero_iff v00).mp (by rw [hdot, gDot_spinVec_self, mul_zero])
  obtain ⟨p1, p1', hp01⟩ := (gDot_G0_self_eq_zero_iff v01).mp (by rw [hdot, gDot_spinVec_self, mul_zero])
  obtain ⟨q0, q0', hp10⟩ := (gDot_G0_self_eq_zero_iff v10).mp (by rw [hdot, gDot_spinVec_self, mul_zero])
  obtain ⟨q1, q1', hp11⟩ := (gDot_G0_self_eq_zero_iff v11).mp (by rw [hdot, gDot_spinVec_self, mul_zero])
  have h00_01 : spDot p0 p1 * spDot p0' p1' = 0 := by
    have := hdot (spinVec ![1, 0] ![1, 0]) (spinVec ![1, 0] ![0, 1])
    rw [show A.mulVec (spinVec ![1, 0] ![1, 0]) = v00 from rfl,
      show A.mulVec (spinVec ![1, 0] ![0, 1]) = v01 from rfl,
      hp00, hp01, gDot_spinVec, gDot_spinVec] at this
    simpa [spDot] using this
  have h00_10 : spDot p0 q0 * spDot p0' q0' = 0 := by
    have := hdot (spinVec ![1, 0] ![1, 0]) (spinVec ![0, 1] ![1, 0])
    rw [show A.mulVec (spinVec ![1, 0] ![1, 0]) = v00 from rfl,
      show A.mulVec (spinVec ![0, 1] ![1, 0]) = v10 from rfl,
      hp00, hp10, gDot_spinVec, gDot_spinVec] at this
    simpa [spDot] using this
  have h00_11 : spDot p0 q1 * spDot p0' q1' = c := by
    have := hdot (spinVec ![1, 0] ![1, 0]) (spinVec ![0, 1] ![0, 1])
    rw [show A.mulVec (spinVec ![1, 0] ![1, 0]) = v00 from rfl,
      show A.mulVec (spinVec ![0, 1] ![0, 1]) = v11 from rfl,
      hp00, hp11, gDot_spinVec, gDot_spinVec] at this
    simpa [spDot] using this
  have h01_10 : spDot p1 q0 * spDot p1' q0' = -c := by
    have := hdot (spinVec ![1, 0] ![0, 1]) (spinVec ![0, 1] ![1, 0])
    rw [show A.mulVec (spinVec ![1, 0] ![0, 1]) = v01 from rfl,
      show A.mulVec (spinVec ![0, 1] ![1, 0]) = v10 from rfl,
      hp01, hp10, gDot_spinVec, gDot_spinVec] at this
    simpa [spDot] using this
  have h01_11 : spDot p1 q1 * spDot p1' q1' = 0 := by
    have := hdot (spinVec ![1, 0] ![0, 1]) (spinVec ![0, 1] ![0, 1])
    rw [show A.mulVec (spinVec ![1, 0] ![0, 1]) = v01 from rfl,
      show A.mulVec (spinVec ![0, 1] ![0, 1]) = v11 from rfl,
      hp01, hp11, gDot_spinVec, gDot_spinVec] at this
    simpa [spDot] using this
  have h10_11 : spDot q0 q1 * spDot q0' q1' = 0 := by
    have := hdot (spinVec ![0, 1] ![1, 0]) (spinVec ![0, 1] ![0, 1])
    rw [show A.mulVec (spinVec ![0, 1] ![1, 0]) = v10 from rfl,
      show A.mulVec (spinVec ![0, 1] ![0, 1]) = v11 from rfl,
      hp10, hp11, gDot_spinVec, gDot_spinVec] at this
    simpa [spDot] using this
  have hcolin : ∀ u v : Vec2 K, spDot u v = 0 → u ≠ 0 → ∃ lam : K, v = lam • u := by
    intro u v huv hu
    by_cases hu0 : u 0 = 0
    · have hu1 : u 1 ≠ 0 := fun h1 ↦ hu (by ext i; fin_cases i <;> simp [hu0, h1])
      refine ⟨v 1 * (u 1)⁻¹, ?_⟩
      ext i; fin_cases i
      · have huv' : u 1 * v 0 = 0 := by
          simp only [spDot, hu0, zero_mul, zero_sub, neg_eq_zero] at huv
          exact huv
        have hv0 : v 0 = 0 := (mul_eq_zero.mp huv').resolve_left hu1
        simp [hu0, hv0]
      · simp [mul_assoc, inv_mul_cancel₀ hu1]
    · refine ⟨v 0 * (u 0)⁻¹, ?_⟩
      ext i; fin_cases i
      · simp [mul_assoc, inv_mul_cancel₀ hu0]
      · simp only [Pi.smul_apply, smul_eq_mul]
        have h1 : u 0 * v 1 = u 1 * v 0 := sub_eq_zero.mp huv
        calc v 1 = (u 0 * v 1) * (u 0)⁻¹ := by field_simp [hu0]
          _ = (u 1 * v 0) * (u 0)⁻¹ := by rw [h1]
          _ = v 0 * (u 0)⁻¹ * u 1 := by ring
  have hp0_ne : p0 ≠ 0 := fun h ↦ by
    have : spDot p0 q1 = 0 := by simp [h, spDot]
    rw [this, zero_mul] at h00_11; exact hc h00_11.symm
  have hp0'_ne : p0' ≠ 0 := fun h ↦ by
    have : spDot p0' q1' = 0 := by simp [h, spDot]
    rw [this, mul_zero] at h00_11; exact hc h00_11.symm
  rcases mul_eq_zero.mp h00_01 with hp01_l | hp01_r
  · obtain ⟨lam1, rfl⟩ := hcolin p0 p1 hp01_l hp0_ne
    have hlam1_ne : lam1 ≠ 0 := fun h ↦ by
      simp [h, spDot] at h01_10; exact hc h01_10
    have hp0q0_ne : spDot p0 q0 ≠ 0 := fun h ↦ by
      have : spDot (lam1 • p0) q0 = 0 := by
        simp only [spDot, Pi.smul_apply, smul_eq_mul] at h ⊢; linear_combination lam1 * h
      rw [this, zero_mul] at h01_10; exact hc (neg_eq_zero.mp h01_10.symm)
    obtain ⟨mu0, rfl⟩ := hcolin p0' q0' ((mul_eq_zero.mp h00_10).resolve_left hp0q0_ne) hp0'_ne
    have hmu0_ne : mu0 ≠ 0 := fun h ↦ by
      simp [h, spDot] at h01_10; exact hc h01_10
    have hp0q1_ne : spDot p0 q1 ≠ 0 := left_ne_zero_of_mul (by rw [h00_11]; exact hc)
    have hp1'q1' : spDot p1' q1' = 0 := by
      have h1 : lam1 * spDot p0 q1 * spDot p1' q1' = 0 := by
        rw [← h01_11]; simp only [spDot, Pi.smul_apply, smul_eq_mul]; ring
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hlam1_ne hp0q1_ne)
    have hp1'_ne : p1' ≠ 0 := fun h ↦ by
      simp [h, spDot] at h01_10; exact hc h01_10
    obtain ⟨nu1, rfl⟩ := hcolin p1' q1' hp1'q1' hp1'_ne
    have hp0'p1'_ne : spDot p0' p1' ≠ 0 := fun h ↦ by
      have : spDot p1' (mu0 • p0') = 0 := by simp [spDot] at h ⊢; linear_combination -mu0 * h
      rw [this, mul_zero] at h01_10; exact hc (neg_eq_zero.mp h01_10.symm)
    have hnu1_ne : nu1 ≠ 0 := fun h ↦ by
      simp [h, spDot] at h00_11; exact hc h00_11.symm
    have hq0q1 : spDot q0 q1 = 0 := by
      have h1 : spDot q0 q1 * (mu0 * nu1 * spDot p0' p1') = 0 := by
        rw [← h10_11]; simp only [spDot, Pi.smul_apply, smul_eq_mul]; ring
      exact (mul_eq_zero.mp h1).resolve_right (mul_ne_zero (mul_ne_zero hmu0_ne hnu1_ne) hp0'p1'_ne)
    have hq0_ne : q0 ≠ 0 := fun h ↦ by simp [h, spDot] at hp0q0_ne
    obtain ⟨rho1, rfl⟩ := hcolin q0 q1 hq0q1 hq0_ne
    have hprod_eq : rho1 * nu1 = lam1 * mu0 := by
      have h1 : rho1 * nu1 * (spDot p0 q0 * spDot p0' p1') = c := by
        rw [← h00_11]; simp only [spDot, Pi.smul_apply, smul_eq_mul]; ring
      have h2 : lam1 * mu0 * (spDot p0 q0 * spDot p0' p1') = c := by
        have h2' : -(lam1 * mu0 * (spDot p0 q0 * spDot p0' p1')) = -c := by
          rw [← h01_10]; simp only [spDot, Pi.smul_apply, smul_eq_mul]; ring
        exact neg_inj.mp h2'
      have hdiff : (rho1 * nu1 - lam1 * mu0) * (spDot p0 q0 * spDot p0' p1') = 0 := by
        linear_combination h1 - h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero hp0q0_ne hp0'p1'_ne))
    let A_S : Mat2 K := !![p0 0, mu0 * q0 0; p0 1, mu0 * q0 1]
    let B : Mat2 K := !![p0' 0, lam1 * p1' 0; p0' 1, lam1 * p1' 1]
    refine ⟨A_S, B, ?_, ?_, Or.inl ?_⟩
    · have : A_S.det = mu0 * spDot p0 q0 := by simp [A_S, Matrix.det_fin_two, spDot]; ring
      rw [this]; exact mul_ne_zero hmu0_ne hp0q0_ne
    · have : B.det = lam1 * spDot p0' p1' := by simp [B, Matrix.det_fin_two, spDot]; ring
      rw [this]; exact mul_ne_zero hlam1_ne hp0'p1'_ne
    · ext i j; fin_cases j
      · have := congrFun hp00 i
        fin_cases i <;>
          (simp [v00, spinVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, kron2, A_S, B] at this ⊢;
           linear_combination this)
      · have := congrFun hp01 i
        fin_cases i <;>
          (simp [v01, spinVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, kron2, A_S, B] at this ⊢;
           linear_combination this)
      · have := congrFun hp10 i
        fin_cases i <;>
          (simp [v10, spinVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, kron2, A_S, B] at this ⊢;
           linear_combination this)
      · have := congrFun hp11 i
        fin_cases i <;>
          (simp [v11, spinVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, kron2, A_S, B] at this ⊢;
           first | linear_combination this + q0 0 * p1' 0 * hprod_eq
                 | linear_combination this + q0 0 * p1' 1 * hprod_eq
                 | linear_combination this + q0 1 * p1' 0 * hprod_eq
                 | linear_combination this + q0 1 * p1' 1 * hprod_eq)
  · have htau_spin : ∀ u v : Vec2 K, tauSwap.mulVec (spinVec u v) = spinVec v u := fun u v ↦ by
      ext i; fin_cases i <;>
        (simp [tauSwap, spinVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring)
    let A' := tauSwap * A
    have hA'_eq : A = tauSwap * A' := by
      simp only [A', ← Matrix.mul_assoc, tauSwap_mul_self, Matrix.one_mul]
    have hv00' : A'.mulVec (spinVec ![1, 0] ![1, 0]) = spinVec p0' p0 := by
      rw [show A'.mulVec _ = tauSwap.mulVec v00 by simp [A', v00, Matrix.mulVec_mulVec], hp00, htau_spin]
    have hv01' : A'.mulVec (spinVec ![1, 0] ![0, 1]) = spinVec p1' p1 := by
      rw [show A'.mulVec _ = tauSwap.mulVec v01 by simp [A', v01, Matrix.mulVec_mulVec], hp01, htau_spin]
    have hv10' : A'.mulVec (spinVec ![0, 1] ![1, 0]) = spinVec q0' q0 := by
      rw [show A'.mulVec _ = tauSwap.mulVec v10 by simp [A', v10, Matrix.mulVec_mulVec], hp10, htau_spin]
    have hv11' : A'.mulVec (spinVec ![0, 1] ![0, 1]) = spinVec q1' q1 := by
      rw [show A'.mulVec _ = tauSwap.mulVec v11 by simp [A', v11, Matrix.mulVec_mulVec], hp11, htau_spin]
    obtain ⟨lam1, rfl⟩ := hcolin p0' p1' hp01_r hp0'_ne
    have hlam1_ne : lam1 ≠ 0 := fun h ↦ by
      simp [h, spDot] at h01_10; exact hc h01_10
    have hp0'q0'_ne : spDot p0' q0' ≠ 0 := fun h ↦ by
      have : spDot (lam1 • p0') q0' = 0 := by
        simp only [spDot, Pi.smul_apply, smul_eq_mul] at h ⊢; linear_combination lam1 * h
      rw [this, mul_zero] at h01_10; exact hc (neg_eq_zero.mp h01_10.symm)
    obtain ⟨mu0, rfl⟩ := hcolin p0 q0 ((mul_eq_zero.mp h00_10).resolve_right hp0'q0'_ne) hp0_ne
    have hmu0_ne : mu0 ≠ 0 := fun h ↦ by
      simp [h, spDot] at h01_10; exact hc h01_10
    have hp0'q1'_ne : spDot p0' q1' ≠ 0 := right_ne_zero_of_mul (by rw [h00_11]; exact hc)
    have hp1q1 : spDot p1 q1 = 0 := by
      have h1 : spDot p1 q1 * (lam1 * spDot p0' q1') = 0 := by
        rw [← h01_11]; simp only [spDot, Pi.smul_apply, smul_eq_mul]; ring
      exact (mul_eq_zero.mp h1).resolve_right (mul_ne_zero hlam1_ne hp0'q1'_ne)
    have hp1_ne : p1 ≠ 0 := fun h ↦ by
      simp [h, spDot] at h01_10; exact hc h01_10
    obtain ⟨nu1, rfl⟩ := hcolin p1 q1 hp1q1 hp1_ne
    have hp0p1_ne : spDot p0 p1 ≠ 0 := fun h ↦ by
      have : spDot p1 (mu0 • p0) = 0 := by simp [spDot] at h ⊢; linear_combination -mu0 * h
      rw [this, zero_mul] at h01_10; exact hc (neg_eq_zero.mp h01_10.symm)
    have hnu1_ne : nu1 ≠ 0 := fun h ↦ by
      simp [h, spDot] at h00_11; exact hc h00_11.symm
    have hq0'q1' : spDot q0' q1' = 0 := by
      have h1 : (mu0 * nu1 * spDot p0 p1) * spDot q0' q1' = 0 := by
        rw [← h10_11]; simp only [spDot, Pi.smul_apply, smul_eq_mul]; ring
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (mul_ne_zero hmu0_ne hnu1_ne) hp0p1_ne)
    have hq0'_ne : q0' ≠ 0 := fun h ↦ by simp [h, spDot] at hp0'q0'_ne
    obtain ⟨rho1, rfl⟩ := hcolin q0' q1' hq0'q1' hq0'_ne
    have hprod_eq : rho1 * nu1 = lam1 * mu0 := by
      have h1 : rho1 * nu1 * (spDot p0 p1 * spDot p0' q0') = c := by
        rw [← h00_11]; simp only [spDot, Pi.smul_apply, smul_eq_mul]; ring
      have h2 : lam1 * mu0 * (spDot p0 p1 * spDot p0' q0') = c := by
        have h2' : -(lam1 * mu0 * (spDot p0 p1 * spDot p0' q0')) = -c := by
          rw [← h01_10]; simp only [spDot, Pi.smul_apply, smul_eq_mul]; ring
        exact neg_inj.mp h2'
      have hdiff : (rho1 * nu1 - lam1 * mu0) * (spDot p0 p1 * spDot p0' q0') = 0 := by
        linear_combination h1 - h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero hp0p1_ne hp0'q0'_ne))
    let A_S : Mat2 K := !![p0' 0, mu0 * q0' 0; p0' 1, mu0 * q0' 1]
    let B : Mat2 K := !![p0 0, lam1 * p1 0; p0 1, lam1 * p1 1]
    refine ⟨A_S, B, ?_, ?_, Or.inr ?_⟩
    · have : A_S.det = mu0 * spDot p0' q0' := by simp [A_S, Matrix.det_fin_two, spDot]; ring
      rw [this]; exact mul_ne_zero hmu0_ne hp0'q0'_ne
    · have : B.det = lam1 * spDot p0 p1 := by simp [B, Matrix.det_fin_two, spDot]; ring
      rw [this]; exact mul_ne_zero hlam1_ne hp0p1_ne
    · rw [hA'_eq]; congr 1
      ext i j; fin_cases j
      · have := congrFun hv00' i
        fin_cases i <;>
          (simp [spinVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, kron2, A_S, B] at this ⊢;
           linear_combination this)
      · have := congrFun hv01' i
        fin_cases i <;>
          (simp [spinVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, kron2, A_S, B] at this ⊢;
           linear_combination this)
      · have := congrFun hv10' i
        fin_cases i <;>
          (simp [spinVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, kron2, A_S, B] at this ⊢;
           linear_combination this)
      · have := congrFun hv11' i
        fin_cases i <;>
          (simp [spinVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, kron2, A_S, B] at this ⊢;
           first | linear_combination this + q0' 0 * p1 0 * hprod_eq
                 | linear_combination this + q0' 0 * p1 1 * hprod_eq
                 | linear_combination this + q0' 1 * p1 0 * hprod_eq
                 | linear_combination this + q0' 1 * p1 1 * hprod_eq)

private lemma e3G0_smul (t : K) (U : Mat4 K) : e3G0 (t • U) = t ^ 3 * e3G0 U := by
  simp only [e3G0_expand, Matrix.smul_apply, smul_eq_mul]; ring

/-- **Proposition 7.1(ii) (Isotropy at `L₀`):** Any `g ∈ Stab_{Sp(8, K)}(L₀)` sending
`universalForm M` to a nonzero multiple of `universalForm M'` induces `GL2Equiv M M'`. -/
theorem prop_7_1_isotropy [CharZero K] [IsAlgClosed K] {M M' : BinaryQuartic K}
    {g : symplecticGroup (Fin 4) K} {c : K} (hc : c ≠ 0)
    (hfix : Matrix.toRows₂ (g.val * baseFrame) = 0)
    (hrel : ∀ L : Frame4 K, IsLagrangian L → universalForm M (g.val * L) = c * universalForm M' L) :
    GL2Equiv M M' := by
  obtain ⟨A, hAdet, S, hSsym, hg⟩ := stab_baseFrame_decomp hfix
  let F₁ : Frame4 K → K := spPullback (gCongr A hAdet) (universalForm M)
  have hF₁pl : IsPluckerForm F₁ := (isPluckerForm_universalForm M).pullback _
  have hF₁_eq : ∀ U : Mat4 K, U.IsSymm →
      F₁ (graphFrame U) =
        A.det * universalAffine M (A⁻¹.transpose * U * A⁻¹) := fun U hU ↦ by
    dsimp only [F₁]
    rw [spPullback_gCongr_graphFrame (isPluckerForm_universalForm M) A hAdet U]
    have hUs : (A⁻¹.transpose * U * A⁻¹).IsSymm := by
      show (A⁻¹.transpose * U * A⁻¹).transpose = A⁻¹.transpose * U * A⁻¹
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hU.eq, Matrix.mul_assoc]
    rw [universalForm_graphFrame M hUs]
  have hsheareq : ∀ U : Mat4 K, U.IsSymm →
      spPullback (gShear S hSsym) F₁ (graphFrame U) = c * universalAffine M' U := fun U hU ↦ by
    have h1 := hrel (graphFrame U) (isLagrangian_graphFrame hU)
    have hgmul : g.val * graphFrame U = (gCongr A hAdet).val * ((gShear S hSsym).val * graphFrame U) := by
      rw [hg]; simp [Matrix.mul_assoc]
    dsimp only [F₁, spPullback]
    rw [← hgmul, h1, universalForm_graphFrame M' hU]
  have hF₁0 : F₁ baseFrame = 0 := by
    have h0 := hF₁_eq 0 isSymm_zero
    simpa [baseFrame, universalAffine, halfWeylForm, e3G0_expand, det_fin_four] using h0
  have hsym_univ : ∀ Q : BinaryQuartic K, symbolMat (affineEval (universalForm Q)) 0 = G0 := fun Q ↦ by
    have hdec : ∀ U : Mat4 K, U.IsSymm →
        universalForm Q (graphFrame U) =
          0 + (G0 * U).trace + halfWeylForm Q U + oppHalfWeylForm 0 U + ricciForm 0 U
            + ((-(invI Q / 4) • G0) * U.adjugate).trace + (-invJ Q) * U.det := fun U hU ↦ by
      rw [universalForm_graphFrame Q hU, universalAffine]
      have hopp : oppHalfWeylForm 0 U = 0 := by simp [oppHalfWeylForm, halfWeylForm]
      have hric : ricciForm 0 U = 0 := by simp [ricciForm]
      rw [hopp, hric, e3G0, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      ring
    exact (affine_decomp_derivs G0_isSymm hdec).2.2.1
  have hsym_F₁ : symbolMat (affineEval F₁) 0 = A.det • (A⁻¹ * G0 * A⁻¹.transpose) := by
    rw [symbolMat_gCongr (isPluckerForm_universalForm M) A hAdet, hsym_univ M]
  have ⟨_, _, hsym_sh, h2sh_all, _⟩ := shear_jets hF₁pl hF₁0 hSsym
  have hsym_M' : symbolMat (affineEval (spPullback (gShear S hSsym) F₁)) 0 = c • G0 := by
    have hscale : ∀ U : Mat4 K, U.IsSymm →
        spPullback (gShear S hSsym) F₁ (graphFrame U) = c * universalForm M' (graphFrame U) :=
      fun U hU ↦ by rw [hsheareq U hU, universalForm_graphFrame M' hU]
    rw [symbolMat_scale_symm hscale, hsym_univ M']
  set P : Mat4 K := A⁻¹
  have hP_conf : P.transpose * G0 * P = (c * A.det⁻¹) • G0 := by
    have h1 : A.det • (P * G0 * P.transpose) = c • G0 :=
      hsym_F₁.symm.trans (hsym_sh.symm.trans hsym_M')
    have h2 : P * G0 * P.transpose = (c * A.det⁻¹) • G0 := by
      have := congrArg (A.det⁻¹ • ·) h1
      simpa [smul_smul, inv_mul_cancel₀ hAdet.ne_zero, mul_comm c A.det⁻¹] using this
    have hPdet : IsUnit P.det := by
      have : A.det * A⁻¹.det = 1 := by
        rw [← Matrix.det_mul, Matrix.mul_nonsing_inv A hAdet, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one this)
    have h4 : P * (G0 * (P.transpose * G0 * P)) = (c * A.det⁻¹) • P := by
      calc P * (G0 * (P.transpose * G0 * P))
          = (P * G0 * P.transpose) * (G0 * P) := by simp only [Matrix.mul_assoc]
        _ = ((c * A.det⁻¹) • G0) * (G0 * P) := by rw [h2]
        _ = (c * A.det⁻¹) • ((G0 * G0) * P) := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
        _ = (c * A.det⁻¹) • P := by rw [G0_mul_self, Matrix.one_mul]
    have h5 := congrArg (fun X ↦ G0 * (P⁻¹ * X)) h4
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hPdet, G0_mul_self, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul] using h5
  obtain ⟨A_S, B, hAS, hB, hPfac⟩ :=
    conformal_G0_factorization (mul_ne_zero hc (inv_ne_zero hAdet.ne_zero)) hP_conf
  have h2jet : ∀ U : Mat4 K, U.IsSymm →
      c * halfWeylForm M' U =
        A.det * halfWeylForm M (P.transpose * U * P) + c * ricciForm S U := by
    intro U hU
    have h2sh := h2sh_all U hU
    have hlhs : deriv2Diag (affineEval (spPullback (gShear S hSsym) F₁)) 0 U =
        2 * (c * halfWeylForm M' U) := by
      have hp : ∀ t : K, affineEval (spPullback (gShear S hSsym) F₁) (0 + t • U) =
          0 + (c * (G0 * U).trace) * t + (c * halfWeylForm M' U) * t ^ 2
            + (-(c * (invI M' / 4) * e3G0 U)) * t ^ 3 + (-(c * invJ M' * U.det)) * t ^ 4 := fun t ↦ by
        rw [zero_add, affineEval, hsheareq (t • U) (hU.smul t), universalAffine,
          Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, halfWeylForm_smul,
          e3G0_smul, Matrix.det_smul, Fintype.card_fin]
        ring
      exact deriv2Diag_eq_of_poly4 hp
    have hrhs_F₁ : deriv2Diag (affineEval F₁) 0 U =
        2 * (A.det * halfWeylForm M (P.transpose * U * P)) := by
      have hp : ∀ t : K, affineEval F₁ (0 + t • U) =
          0 + (A.det * (G0 * (P.transpose * U * P)).trace) * t
            + (A.det * halfWeylForm M (P.transpose * U * P)) * t ^ 2
            + (-(A.det * (invI M / 4) * e3G0 (P.transpose * U * P))) * t ^ 3
            + (-(A.det * invJ M * (P.transpose * U * P).det)) * t ^ 4 := fun t ↦ by
        rw [zero_add, affineEval, hF₁_eq (t • U) (hU.smul t), universalAffine]
        have hsm : A⁻¹.transpose * (t • U) * A⁻¹ = t • (P.transpose * U * P) := by
          simp only [P, Matrix.mul_smul, Matrix.smul_mul]
        rw [hsm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, halfWeylForm_smul,
          e3G0_smul, Matrix.det_smul, Fintype.card_fin]
        ring
      exact deriv2Diag_eq_of_poly4 hp
    have hsymF₁_eq : symbolMat (affineEval F₁) 0 = c • G0 := hsym_sh.symm.trans hsym_M'
    rw [hlhs, hrhs_F₁, hsymF₁_eq] at h2sh
    have hric : ricciForm S U = (G0 * U).trace * (S * U).trace - (G0 * U * S * U).trace := rfl
    have htr1 : ((c • G0) * U).trace = c * (G0 * U).trace := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have htr2 : ((c • G0) * U * S * U).trace = c * (G0 * U * S * U).trace := by
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [htr1, htr2] at h2sh
    have : 2 * (c * halfWeylForm M' U) =
        2 * (A.det * halfWeylForm M (P.transpose * U * P) + c * ricciForm S U) := by
      rw [hric]; linear_combination h2sh
    exact mul_left_cancel₀ two_ne_zero this
  rcases hPfac with hPeq | hPeq
  · have hdiff : ∀ U : Mat4 K, U.IsSymm →
        halfWeylForm (c • M' - (A.det * A_S.det ^ 2) • quarticComp B.transpose M) U
          + oppHalfWeylForm 0 U + ricciForm ((-c) • S) U = 0 := fun U hU ↦ by
      have h1 := h2jet U hU
      rw [hPeq, halfWeylForm_kron2 M A_S B hU] at h1
      have hW_sub : halfWeylForm (c • M' - (A.det * A_S.det ^ 2) • quarticComp B.transpose M) U =
          c * halfWeylForm M' U - (A.det * A_S.det ^ 2) * halfWeylForm (quarticComp B.transpose M) U := by
        simp only [halfWeylForm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hR_neg : ricciForm ((-c) • S) U = -c * ricciForm S U := by
        simp only [ricciForm, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
      have hopp : oppHalfWeylForm 0 U = 0 := by simp [oppHalfWeylForm, halfWeylForm]
      rw [hW_sub, hR_neg, hopp]
      linear_combination h1
    have ⟨hMq, _, _⟩ := quad_decomp_unique (hSsym.smul (-c)) hdiff
    set lam : K := A.det * A_S.det ^ 2 * c⁻¹
    have hlam_ne : lam ≠ 0 := mul_ne_zero (mul_ne_zero hAdet.ne_zero (pow_ne_zero 2 hAS)) (inv_ne_zero hc)
    obtain ⟨r, hr⟩ := exists_sq_eq lam
    obtain ⟨s, hs⟩ := exists_sq_eq r
    have hs_ne : s ≠ 0 := fun hs0 ↦ hlam_ne (by rw [← hr, ← hs, hs0]; ring)
    refine ⟨s • B.transpose, ?_, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hs_ne) hB)
    · have hMeq : M' = lam • quarticComp B.transpose M := by
        ext k
        have hk := congrFun hMq k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
        have h2 : c * M' k = A.det * A_S.det ^ 2 * quarticComp B.transpose M k := sub_eq_zero.mp hk
        simp only [Pi.smul_apply, smul_eq_mul, lam]
        calc M' k = (c * M' k) * c⁻¹ := by field_simp [hc]
          _ = (A.det * A_S.det ^ 2 * quarticComp B.transpose M k) * c⁻¹ := by rw [h2]
          _ = A.det * A_S.det ^ 2 * c⁻¹ * quarticComp B.transpose M k := by ring
      rw [hMeq]
      have hs4 : lam = s ^ 4 := by rw [← hr, ← hs]; ring
      rw [hs4]
      ext k
      fin_cases k <;> (simp [quarticComp, quarticPolar_expand]; ring)
  · have hW_opp : ∀ U : Mat4 K, U.IsSymm →
        halfWeylForm M ((tauSwap * kron2 A_S B).transpose * U * (tauSwap * kron2 A_S B)) =
          A_S.det ^ 2 * oppHalfWeylForm (quarticComp B.transpose M) U := fun U hU ↦ by
      have hUs : (tauSwap.transpose * U * tauSwap).IsSymm := by
        show (tauSwap.transpose * U * tauSwap).transpose = _
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hU.eq, Matrix.mul_assoc]
      have hmul : (tauSwap * kron2 A_S B).transpose * U * (tauSwap * kron2 A_S B) =
          (kron2 A_S B).transpose * (tauSwap.transpose * U * tauSwap) * kron2 A_S B := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      rw [hmul, halfWeylForm_kron2 M A_S B hUs, oppHalfWeylForm]
    have hdiff : ∀ U : Mat4 K, U.IsSymm →
        halfWeylForm (c • M') U
          + oppHalfWeylForm ((-(A.det * A_S.det ^ 2)) • quarticComp B.transpose M) U
          + ricciForm ((-c) • S) U = 0 := fun U hU ↦ by
      have h1 := h2jet U hU
      rw [hPeq, hW_opp U hU] at h1
      have hW1 : halfWeylForm (c • M') U = c * halfWeylForm M' U := by
        simp only [halfWeylForm, Pi.smul_apply, smul_eq_mul]; ring
      have hW2 : oppHalfWeylForm ((-(A.det * A_S.det ^ 2)) • quarticComp B.transpose M) U =
          -(A.det * A_S.det ^ 2) * oppHalfWeylForm (quarticComp B.transpose M) U := by
        simp only [oppHalfWeylForm, halfWeylForm, Pi.smul_apply, smul_eq_mul]; ring
      have hR : ricciForm ((-c) • S) U = -c * ricciForm S U := by
        simp only [ricciForm, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
      rw [hW1, hW2, hR]; linear_combination h1
    have ⟨hcM', hBM, _⟩ := quad_decomp_unique (hSsym.smul (-c)) hdiff
    have hM'0 : M' = 0 := by
      ext k; have hk := congrFun hcM' k
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      exact (mul_eq_zero.mp hk).resolve_left hc
    have hBM0 : quarticComp B.transpose M = 0 := by
      ext k; have hk := congrFun hBM k
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      exact (mul_eq_zero.mp hk).resolve_left (neg_ne_zero.mpr (mul_ne_zero hAdet.ne_zero (pow_ne_zero 2 hAS)))
    have hM0 : M = 0 := by
      have hBTu : IsUnit B.transpose.det := isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hB)
      apply binaryQuartic_eq_zero_of_eval
      intro v
      have hv : quarticEval (quarticComp B.transpose M) (B.transpose⁻¹.mulVec v) = 0 := by
        rw [hBM0]; simp [quarticEval]
      have hcomp_ev : ∀ (g : Mat2 K) (w : Vec2 K),
          quarticEval (quarticComp g M) w = quarticEval M (g.mulVec w) := fun g w ↦ by
        simp [quarticEval, quarticComp, quarticPolar_expand, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
        ring
      rw [hcomp_ev, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBTu, Matrix.one_mulVec] at hv
      exact hv
    rw [hM0, hM'0]
    exact ⟨1, by simp, by ext k; fin_cases k <;> simp [quarticComp, quarticPolar_expand]⟩

end Isotropy

end Sma4D
