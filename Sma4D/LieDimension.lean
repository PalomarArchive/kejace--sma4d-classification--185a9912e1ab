module

public import Sma4D.Defs
public import Sma4D.Symmetries
import Sma4D.SpinorCalculus
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lie-Algebra Stabilizer Dimension (Theorem 1.2(iii))

This module proves:
- **Theorem 1.2(iii) (`thm_1_2_lie_symmetry_dimension`):** for every binary quartic `M`
  over a field of characteristic zero,
  `Module.finrank K (lieStabSp8 (universalForm M)) = 12 + Module.finrank K (lieStabGL2 M)`.
- **Explicit Petrov dimensions (`lie_symmetry_dims_by_petrov`):**
  `16, 14, 13, 13, 12, 12` for Petrov types `O, N, III, D, II, I`.
-/

namespace Sma4D

open Matrix

section LieDimension

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Finite-dimensionality of `Sp8Lie K` (via injection into `Mat4 K × Mat4 K × Mat4 K`). -/
instance instFiniteDimensionalSp8Lie : FiniteDimensional K (Sp8Lie K) := by
  let f : Sp8Lie K →ₗ[K] Mat4 K × Mat4 K × Mat4 K :=
    { toFun := fun Z ↦ (Z.alpha, Z.beta, Z.gamma)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective f := fun X Y h ↦
    Sp8Lie.ext (congrArg Prod.fst h) (congrArg (fun p ↦ p.2.1) h) (congrArg (fun p ↦ p.2.2) h)
  exact FiniteDimensional.of_injective f hinj

/-- The 9-dimensional tangent space `T_{L₀} X_M = {γ ∈ Sym₄(K) | tr(G₀ γ) = 0}`. -/
def tangentSpace9 (K : Type*) [CommRing K] : Submodule K (Mat4 K) where
  carrier := { γ | γ.IsSymm ∧ (G0 * γ).trace = (0 : K) }
  zero_mem' := ⟨isSymm_zero, by simp⟩
  add_mem' := fun ⟨hs1, ht1⟩ ⟨hs2, ht2⟩ ↦
    ⟨hs1.add hs2, by rw [Matrix.mul_add, Matrix.trace_add, ht1, ht2, add_zero]⟩
  smul_mem' := fun c _ ⟨hs, ht⟩ ↦
    ⟨hs.smul c, by rw [Matrix.mul_smul, Matrix.trace_smul, ht, smul_zero]⟩

/-- Explicit linear equivalence `tangentSpace9 K ≃ₗ[K] (Fin 9 → K)`. -/
def tangentSpace9Equiv : tangentSpace9 K ≃ₗ[K] (Fin 9 → K) where
  toFun γ := ![γ.1 0 0, γ.1 0 1, γ.1 1 1, γ.1 0 2, γ.1 0 3, γ.1 1 3, γ.1 2 2, γ.1 2 3, γ.1 3 3]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  invFun v := ⟨!![v 0, v 1, v 3, v 4; v 1, v 2, v 4, v 5; v 3, v 4, v 6, v 7; v 4, v 5, v 7, v 8],
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp,
     by simp [G0_trace_mul]⟩⟩
  left_inv γ := by
    apply Subtype.ext
    have hs : γ.1.IsSymm := γ.2.1
    have ht : (G0 * γ.1).trace = 0 := γ.2.2
    rw [G0_trace_mul] at ht
    have hs01 : γ.1 1 0 = γ.1 0 1 := congrFun (congrFun hs 0) 1
    have hs02 : γ.1 2 0 = γ.1 0 2 := congrFun (congrFun hs 0) 2
    have hs03 : γ.1 3 0 = γ.1 0 3 := congrFun (congrFun hs 0) 3
    have hs12 : γ.1 2 1 = γ.1 1 2 := congrFun (congrFun hs 1) 2
    have hs13 : γ.1 3 1 = γ.1 1 3 := congrFun (congrFun hs 1) 3
    have hs23 : γ.1 3 2 = γ.1 2 3 := congrFun (congrFun hs 2) 3
    have h0312 : γ.1 1 2 = γ.1 0 3 := by
      rw [hs03, hs12] at ht
      have : 2 * (γ.1 0 3 - γ.1 1 2) = 0 := by linear_combination ht
      exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left two_ne_zero)).symm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hs01, hs02, hs03, hs12, hs13, hs23, h0312]
  right_inv v := by ext i; fin_cases i <;> simp

theorem finrank_tangentSpace9 : Module.finrank K (tangentSpace9 K) = 9 := by
  rw [tangentSpace9Equiv.finrank_eq, Module.finrank_fin_fun]

/-- Conjugate of a `Sp8Lie` element under `U ↦ P U Pᵀ`:
`γ' = P⁻¹ γ P⁻¹ᵀ`, `α' = Pᵀ α P⁻¹ᵀ`, `β' = Pᵀ β P`. -/
noncomputable def sp8LieCongr (P : Mat4 K) (Z : Sp8Lie K) : Sp8Lie K where
  alpha := P.transpose * Z.alpha * P⁻¹.transpose
  beta := P.transpose * Z.beta * P
  gamma := P⁻¹ * Z.gamma * P⁻¹.transpose
  beta_symm := by
    show (P.transpose * Z.beta * P).transpose = _
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Z.beta_symm.eq, Matrix.mul_assoc]
  gamma_symm := by
    show (P⁻¹ * Z.gamma * P⁻¹.transpose).transpose = _
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Z.gamma_symm.eq, Matrix.mul_assoc]

/-- Conjugating `coneSymmetry M κ hκ` by `P = kron2 A_S 1` (`A_S.det = 1`) yields another
symmetry in `lieStabSp8 (universalForm M)`. -/
theorem sp8LieCongr_sl2S_coneSymmetry (M : BinaryQuartic K) (A_S : Mat2 K) (hAS : A_S.det = 1)
    (κ : Mat2 K) (hκ : κ.IsSymm) :
    sp8LieCongr (kron2 A_S 1) (coneSymmetry M κ hκ) ∈ lieStabSp8 (universalForm M) := by
  set P := kron2 A_S 1
  have hPu : IsUnit P.det := by rw [kron2_det, hAS, Matrix.det_one]; simp
  have hP_Pinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPu
  have hPinv_P : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPu
  have hPinvT_PT : P⁻¹.transpose * P.transpose = 1 := by
    rw [← Matrix.transpose_mul, hP_Pinv, Matrix.transpose_one]
  refine ⟨0, fun U hU ↦ ?_⟩
  rw [zero_mul]
  set V : Mat4 K := P * U * P.transpose
  have hV : V.IsSymm := by
    show (P * U * P.transpose).transpose = P * U * P.transpose
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hU.eq, Matrix.mul_assoc]
  have hinv_F : ∀ W : Mat4 K, W.IsSymm →
      universalAffine M (P * W * P.transpose) = universalAffine M W := fun W hW ↦ by
    have h := universalAffine_kron2 M A_S.transpose 1
      (by rw [Matrix.det_transpose, hAS, Matrix.det_one]) hW
    rw [Matrix.det_one, one_pow, one_mul, Matrix.transpose_one] at h
    have hcomp1 : quarticComp (1 : Mat2 K) M = M := by
      ext k; fin_cases k <;> simp [quarticComp, quarticPolar_expand]
    rw [hcomp1] at h
    simpa [P, kron2_transpose, Matrix.transpose_one] using h
  have hd1_invar : ∀ H : Mat4 K, H.IsSymm →
      deriv1 (affineEval (universalForm M)) U H =
        deriv1 (affineEval (universalForm M)) V (P * H * P.transpose) := fun H hH ↦ by
    have hsm : ∀ t : K,
        affineEval (universalForm M) (U + t • H) =
          affineEval (universalForm M) (V + t • (P * H * P.transpose)) := fun t ↦ by
      have hUs : (U + t • H).IsSymm := hU.add (hH.smul t)
      have hPH : (P * H * P.transpose).IsSymm := by
        show (P * H * P.transpose).transpose = _
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hH.eq, Matrix.mul_assoc]
      have hVs : (V + t • (P * H * P.transpose)).IsSymm := hV.add (hPH.smul t)
      rw [affineEval, universalForm_graphFrame M hUs, affineEval, universalForm_graphFrame M hVs,
        ← hinv_F (U + t • H) hUs]
      congr 1
      simp only [V, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hm2 : U - (2 : K) • H = U + (-2 : K) • H := by simp [sub_eq_add_neg]
    have hm1 : U - H = U + (-1 : K) • H := by simp [sub_eq_add_neg]
    have hp1 : U + H = U + (1 : K) • H := by simp
    have hm2' : V - (2 : K) • (P * H * P.transpose) = V + (-2 : K) • (P * H * P.transpose) := by
      simp [sub_eq_add_neg]
    have hm1' : V - P * H * P.transpose = V + (-1 : K) • (P * H * P.transpose) := by
      simp [sub_eq_add_neg]
    have hp1' : V + P * H * P.transpose = V + (1 : K) • (P * H * P.transpose) := by simp
    simp only [deriv1, hm2, hm1, hp1, hm2', hm1', hp1', hsm]
  set Z := coneSymmetry M κ hκ
  set Z' := sp8LieCongr P Z
  set H' := Z'.gamma - Z'.alpha.transpose * U - U * Z'.alpha - U * Z'.beta * U
  set H := Z.gamma - Z.alpha.transpose * V - V * Z.alpha - V * Z.beta * V
  have hH'sym : H'.IsSymm := by
    show H'.transpose = H'
    simp only [H', Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Z'.gamma_symm.eq, Z'.beta_symm.eq, hU.eq, Matrix.mul_assoc]
    abel
  have hHsym : H.IsSymm := by
    show H.transpose = H
    simp only [H, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Z.gamma_symm.eq, Z.beta_symm.eq, hV.eq, Matrix.mul_assoc]
    abel
  have hH_rel : P * H' * P.transpose = H := by
    simp only [H', H, Z', sp8LieCongr, Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, V]
    have t1 : P * (P⁻¹ * Z.gamma * P⁻¹.transpose) * P.transpose = Z.gamma := by
      calc P * (P⁻¹ * Z.gamma * P⁻¹.transpose) * P.transpose
          = (P * P⁻¹) * Z.gamma * (P⁻¹.transpose * P.transpose) := by simp only [Matrix.mul_assoc]
        _ = Z.gamma := by rw [hP_Pinv, hPinvT_PT, Matrix.one_mul, Matrix.mul_one]
    have t2 : P * (P⁻¹ * (Z.alpha.transpose * P) * U) * P.transpose =
        Z.alpha.transpose * (P * U * P.transpose) := by
      calc P * (P⁻¹ * (Z.alpha.transpose * P) * U) * P.transpose
          = (P * P⁻¹) * Z.alpha.transpose * (P * U * P.transpose) := by simp only [Matrix.mul_assoc]
        _ = Z.alpha.transpose * (P * U * P.transpose) := by rw [hP_Pinv, Matrix.one_mul]
    have t3 : P * (U * (P.transpose * Z.alpha * P⁻¹.transpose)) * P.transpose =
        P * U * P.transpose * Z.alpha := by
      calc P * (U * (P.transpose * Z.alpha * P⁻¹.transpose)) * P.transpose
          = (P * U * P.transpose) * Z.alpha * (P⁻¹.transpose * P.transpose) := by
              simp only [Matrix.mul_assoc]
        _ = P * U * P.transpose * Z.alpha := by rw [hPinvT_PT, Matrix.mul_one]
    have t4 : P * (U * (P.transpose * Z.beta * P) * U) * P.transpose =
        P * U * P.transpose * Z.beta * (P * U * P.transpose) := by
      simp only [Matrix.mul_assoc]
    rw [t1, t2, t3, t4]
  have htr_al : Z'.alpha.trace = Z.alpha.trace := by
    calc Z'.alpha.trace
        = ((P.transpose * Z.alpha) * P⁻¹.transpose).trace := rfl
      _ = (P⁻¹.transpose * (P.transpose * Z.alpha)).trace := Matrix.trace_mul_comm _ _
      _ = ((P⁻¹.transpose * P.transpose) * Z.alpha).trace := by simp only [Matrix.mul_assoc]
      _ = Z.alpha.trace := by rw [hPinvT_PT, Matrix.one_mul]
  have htr_be : (Z'.beta * U).trace = (Z.beta * V).trace := by
    calc (Z'.beta * U).trace
        = (P.transpose * (Z.beta * P * U)).trace := by simp only [Z', sp8LieCongr, Matrix.mul_assoc]
      _ = ((Z.beta * P * U) * P.transpose).trace := Matrix.trace_mul_comm _ _
      _ = (Z.beta * V).trace := by simp only [V, Matrix.mul_assoc]
  have hF_eq : affineEval (universalForm M) U = affineEval (universalForm M) V := by
    rw [affineEval, universalForm_graphFrame M hU, affineEval, universalForm_graphFrame M hV,
      ← hinv_F U hU]
  have hsym_tr : ∀ (W H0 : Mat4 K), W.IsSymm → H0.IsSymm →
      (symbolMat (affineEval (universalForm M)) W * H0).trace =
        deriv1 (affineEval (universalForm M)) W H0 := fun W H0 hW hH0 ↦ by
    rw [trace_symbolMat_universalForm M hW hH0, deriv1_universalForm M hW hH0,
      deriv1_halfWeylForm M hW hH0, deriv1_e3G0 hW hH0, deriv1_det_symm hW hH0]
  have hact_eq : sp8LieAct Z' (universalForm M) U = sp8LieAct Z (universalForm M) V := by
    simp only [sp8LieAct]
    rw [hsym_tr U H' hU hH'sym, hsym_tr V H hV hHsym, hd1_invar H' hH'sym, hH_rel,
      htr_al, htr_be, hF_eq]
  rw [hact_eq]
  exact prop_8_2_explicit_cone_symmetries M κ hκ V hV

/-- The translation projection `π_γ : lieStabSp8 (universalForm M) →ₗ[K] tangentSpace9 K`. -/
def gammaProj (M : BinaryQuartic K) :
    lieStabSp8 (universalForm M) →ₗ[K] tangentSpace9 K where
  toFun Z := ⟨Z.1.gamma, ⟨Z.1.gamma_symm, by
    rcases Z.2 with ⟨μ, hμ⟩
    have h0 := hμ 0 isSymm_zero
    rw [sp8LieAct_universalForm_eq Z.1 M isSymm_zero] at h0
    have hu0 : universalAffine M (0 : Mat4 K) = 0 := by
      simp [universalAffine, halfWeylForm, e3G0_expand]
    have hw0 : halfWeylGrad M (0 : Mat4 K) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [halfWeylGrad]
    have he0 : e3Grad (0 : Mat4 K) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [e3Grad]
    have hadj0 : (0 : Mat4 K).adjugate = 0 := by
      rw [adjugate_eq_adj4 isSymm_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp [adj4]
    rw [affineEval, universalForm_graphFrame M isSymm_zero] at h0
    simpa [hu0, hw0, he0, hadj0] using h0⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CharZero K] in
private lemma kron2_W_conj_conePoint (a b c : K) :
    (kron2 !![0, 1; -1, 0] (1 : Mat2 K))⁻¹ * conePoint !![a, b; b, c] *
      (kron2 !![0, 1; -1, 0] (1 : Mat2 K))⁻¹.transpose =
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, a, b; 0, 0, b, c] := by
  have hinv : (kron2 !![0, 1; -1, 0] (1 : Mat2 K))⁻¹ =
      !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [kron2, Matrix.mul_apply, Fin.sum_univ_four]
  have hc : conePoint !![a, b; b, c] = !![a, b, 0, 0; b, c, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [conePoint, block4]
  have h1 : (!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] : Mat4 K) *
      !![a, b, 0, 0; b, c, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] =
      !![0, 0, 0, 0; 0, 0, 0, 0; a, b, 0, 0; b, c, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  rw [hinv, hc, h1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

omit [CharZero K] in
private lemma kron2_U_conj_conePoint (a b c : K) :
    (kron2 !![1, 0; -1, 1] (1 : Mat2 K))⁻¹ * conePoint !![a, b; b, c] *
      (kron2 !![1, 0; -1, 1] (1 : Mat2 K))⁻¹.transpose =
    !![a, b, a, b; b, c, b, c; a, b, a, b; b, c, b, c] := by
  have hinv : (kron2 !![1, 0; -1, 1] (1 : Mat2 K))⁻¹ =
      !![1, 0, 0, 0; 0, 1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [kron2, Matrix.mul_apply, Fin.sum_univ_four]
  have hc : conePoint !![a, b; b, c] = !![a, b, 0, 0; b, c, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [conePoint, block4]
  have h1 : (!![1, 0, 0, 0; 0, 1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1] : Mat4 K) *
      !![a, b, 0, 0; b, c, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] =
      !![a, b, 0, 0; b, c, 0, 0; a, b, 0, 0; b, c, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  rw [hinv, hc, h1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- `gammaProj M` is surjective onto the 9-dimensional tangent space `T_{L₀} X_M`. -/
theorem gammaProj_surjective (M : BinaryQuartic K) :
    Function.Surjective (gammaProj M) := by
  intro ⟨γ, hγ⟩
  have hγsym : γ.IsSymm := hγ.1
  have hγtr : (G0 * γ).trace = 0 := hγ.2
  have hs01 : γ 1 0 = γ 0 1 := congrFun (congrFun hγsym 0) 1
  have hs02 : γ 2 0 = γ 0 2 := congrFun (congrFun hγsym 0) 2
  have hs03 : γ 3 0 = γ 0 3 := congrFun (congrFun hγsym 0) 3
  have hs12 : γ 2 1 = γ 1 2 := congrFun (congrFun hγsym 1) 2
  have hs13 : γ 3 1 = γ 1 3 := congrFun (congrFun hγsym 1) 3
  have hs23 : γ 3 2 = γ 2 3 := congrFun (congrFun hγsym 2) 3
  have h0312 : γ 1 2 = γ 0 3 := by
    rw [G0_trace_mul, hs03, hs12] at hγtr
    have : 2 * (γ 0 3 - γ 1 2) = 0 := by linear_combination hγtr
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left two_ne_zero)).symm
  let κP : Mat2 K := !![γ 0 0, γ 0 1; γ 0 1, γ 1 1]
  let κQ : Mat2 K := !![γ 0 2, γ 0 3; γ 0 3, γ 1 3]
  let κR : Mat2 K := !![γ 2 2, γ 2 3; γ 2 3, γ 3 3]
  have hP : κP.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [κP]
  have hQ : κQ.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [κQ]
  have hR : κR.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [κR]
  let A_W : Mat2 K := !![0, 1; -1, 0]
  let A_U : Mat2 K := !![1, 0; -1, 1]
  have hAW : A_W.det = 1 := by simp [A_W, Matrix.det_fin_two]
  have hAU : A_U.det = 1 := by simp [A_U, Matrix.det_fin_two]
  have hPQ : (κP - κQ).IsSymm := hP.sub hQ
  have hRQ : (κR - κQ).IsSymm := hR.sub hQ
  let Z1 := coneSymmetry M (κP - κQ) hPQ
  let Z2 := sp8LieCongr (kron2 A_W 1) (coneSymmetry M (κR - κQ) hRQ)
  let Z3 := sp8LieCongr (kron2 A_U 1) (coneSymmetry M κQ hQ)
  have hmem : Z1 + Z2 + Z3 ∈ lieStabSp8 (universalForm M) :=
    (lieStabSp8 (universalForm M)).add_mem
      ((lieStabSp8 (universalForm M)).add_mem
        (coneSymmetry_mem_lieStabSp8 M _ hPQ)
        (sp8LieCongr_sl2S_coneSymmetry M A_W hAW _ hRQ))
      (sp8LieCongr_sl2S_coneSymmetry M A_U hAU _ hQ)
  refine ⟨⟨Z1 + Z2 + Z3, hmem⟩, ?_⟩
  apply Subtype.ext
  show (Z1 + Z2 + Z3).gamma = γ
  change Z1.gamma + Z2.gamma + Z3.gamma = γ
  have hZ1 : Z1.gamma = !![γ 0 0 - γ 0 2, γ 0 1 - γ 0 3, 0, 0;
                           γ 0 1 - γ 0 3, γ 1 1 - γ 1 3, 0, 0;
                           0, 0, 0, 0; 0, 0, 0, 0] := by
    have h1 : Z1.gamma = conePoint (κP - κQ) := rfl
    rw [h1]; ext i j; fin_cases i <;> fin_cases j <;> simp [conePoint, block4, κP, κQ]
  have hRQ_eq : κR - κQ = !![γ 2 2 - γ 0 2, γ 2 3 - γ 0 3; γ 2 3 - γ 0 3, γ 3 3 - γ 1 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [κR, κQ]
  have hZ2 : Z2.gamma = !![0, 0, 0, 0; 0, 0, 0, 0;
                           0, 0, γ 2 2 - γ 0 2, γ 2 3 - γ 0 3;
                           0, 0, γ 2 3 - γ 0 3, γ 3 3 - γ 1 3] := by
    show (kron2 A_W 1)⁻¹ * conePoint (κR - κQ) * (kron2 A_W 1)⁻¹.transpose = _
    rw [hRQ_eq]; exact kron2_W_conj_conePoint _ _ _
  have hZ3 : Z3.gamma = !![γ 0 2, γ 0 3, γ 0 2, γ 0 3;
                           γ 0 3, γ 1 3, γ 0 3, γ 1 3;
                           γ 0 2, γ 0 3, γ 0 2, γ 0 3;
                           γ 0 3, γ 1 3, γ 0 3, γ 1 3] := by
    show (kron2 A_U 1)⁻¹ * conePoint κQ * (kron2 A_U 1)⁻¹.transpose = _
    exact kron2_U_conj_conePoint _ _ _
  rw [hZ1, hZ2, hZ3]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hs01, hs02, hs03, hs12, hs13, hs23, h0312]

/-- Infinitesimal `I`-invariance under `lieStabGL2 M`: `gl2InfAct B M = 0 → B.trace * invI M = 0`. -/
theorem gl2InfAct_invI (B : Mat2 K) (M : BinaryQuartic K) (h : gl2InfAct B M = 0) :
    B.trace * invI M = 0 := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  have h3 := congrFun h 3; have h4 := congrFun h 4
  simp only [gl2InfAct, Pi.zero_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2 h3 h4
  have h4I : 4 * (B 0 0 + B 1 1) * invI M = 0 := by
    simp only [invI]
    linear_combination M 4 * h0 - 4 * M 3 * h1 + 6 * M 2 * h2 - 4 * M 1 * h3 + M 0 * h4
  have htr : B.trace = B 0 0 + B 1 1 := by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  rw [htr]
  have h4ne : (4 : K) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp (by linear_combination h4I)).resolve_left h4ne

/-- Infinitesimal `J`-invariance under `lieStabGL2 M`: `gl2InfAct B M = 0 → B.trace * invJ M = 0`. -/
theorem gl2InfAct_invJ (B : Mat2 K) (M : BinaryQuartic K) (h : gl2InfAct B M = 0) :
    B.trace * invJ M = 0 := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  have h3 := congrFun h 3; have h4 := congrFun h 4
  simp only [gl2InfAct, Pi.zero_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2 h3 h4
  have h6J : 6 * (B 0 0 + B 1 1) * invJ M = 0 := by
    simp only [invJ]
    linear_combination (M 2 * M 4 - M 3 ^ 2) * h0 + 2 * (M 2 * M 3 - M 1 * M 4) * h1
      + (M 0 * M 4 + 2 * M 1 * M 3 - 3 * M 2 ^ 2) * h2
      + 2 * (M 1 * M 2 - M 0 * M 3) * h3 + (M 0 * M 2 - M 1 ^ 2) * h4
  have htr : B.trace = B 0 0 + B 1 1 := by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  rw [htr]
  have h6ne : (6 : K) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp (by linear_combination h6J)).resolve_left h6ne

/-- Helper: homogeneity in `t` of `sp8LieAct Z (universalForm M) (t • U) - μ * F_M(t • U)` when `Z.gamma = 0`. -/
private theorem ker_gamma_poly4 (M : BinaryQuartic K) {Z : Sp8Lie K} (hZgam : Z.gamma = 0)
    (μ : K) {U : Mat4 K} (hU : U.IsSymm)
    (hμ : ∀ V : Mat4 K, V.IsSymm → sp8LieAct Z (universalForm M) V = μ * affineEval (universalForm M) V) :
    ∀ t : K,
      0 + ((G0 * (-(Z.alpha.transpose * U) - U * Z.alpha)).trace
          + (Z.alpha.trace - μ) * (G0 * U).trace) * t
        + ((G0 * (-(U * Z.beta * U))).trace
          + (halfWeylGrad M U * (-(Z.alpha.transpose * U) - U * Z.alpha)).trace
          + (Z.alpha.trace - μ) * halfWeylForm M U
          + (Z.beta * U).trace * (G0 * U).trace) * t ^ 2
        + ((halfWeylGrad M U * (-(U * Z.beta * U))).trace
          - (invI M / 4) * (e3Grad U * (-(Z.alpha.transpose * U) - U * Z.alpha)).trace
          + (Z.beta * U).trace * halfWeylForm M U
          - (Z.alpha.trace - μ) * (invI M / 4) * e3G0 U) * t ^ 3
        + (-(invI M / 4) * (e3Grad U * (-(U * Z.beta * U))).trace
          - invJ M * (U.adjugate * (-(Z.alpha.transpose * U) - U * Z.alpha)).trace
          - (Z.beta * U).trace * (invI M / 4) * e3G0 U
          - (Z.alpha.trace - μ) * invJ M * U.det) * t ^ 4 = 0 := fun t ↦ by
  have ht := hμ (t • U) (hU.smul t)
  rw [sp8LieAct_universalForm_eq Z M (hU.smul t), hZgam, zero_sub, affineEval,
    universalForm_graphFrame M (hU.smul t)] at ht
  have hWgr : halfWeylGrad M (t • U) = t • halfWeylGrad M U := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [halfWeylGrad] <;> ring
  have he3gr : e3Grad (t • U) = (t ^ 2) • e3Grad U := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e3Grad] <;> ring
  have hadj_sm : (t • U).adjugate = (t ^ 3) • U.adjugate := by
    rw [Matrix.adjugate_smul]; simp [Fintype.card_fin]
  have ht5_cancel : (U.adjugate * (U * Z.beta * U)).trace = (Z.beta * U).trace * U.det := by
    calc (U.adjugate * (U * Z.beta * U)).trace
        = ((U.adjugate * U) * (Z.beta * U)).trace := by simp only [Matrix.mul_assoc]
      _ = ((U.det • (1 : Mat4 K)) * (Z.beta * U)).trace := by rw [Matrix.adjugate_mul]
      _ = (Z.beta * U).trace * U.det := by
            rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, mul_comm]
  have hu_sm : universalAffine M (t • U) =
      t * (G0 * U).trace + t ^ 2 * halfWeylForm M U
        - t ^ 3 * ((invI M / 4) * e3G0 U) - t ^ 4 * (invJ M * U.det) := by
    have he3_sm : e3G0 (t • U) = t ^ 3 * e3G0 U := by
      simp only [e3G0_expand, Matrix.smul_apply, smul_eq_mul]; ring
    rw [universalAffine, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      halfWeylForm_smul, he3_sm, Matrix.det_smul, Fintype.card_fin]
    ring
  have hmat_sm : -(Z.alpha.transpose * (t • U)) - (t • U) * Z.alpha - (t • U) * Z.beta * (t • U) =
      t • (-(Z.alpha.transpose * U) - U * Z.alpha) + (t ^ 2) • (-(U * Z.beta * U)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  have hbu_sm : (Z.beta * (t • U)).trace = t * (Z.beta * U).trace := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [hmat_sm, hWgr, he3gr, hadj_sm, hu_sm, hbu_sm] at ht
  simp only [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Matrix.mul_neg, Matrix.trace_neg] at ht ⊢
  rw [ht5_cancel] at ht
  linear_combination ht

omit [CharZero K] in
/-- Helper: `e3Grad` homogeneity identity for `Z.alpha = kron2 A_S 1 + kron2 1 B`. -/
private theorem e3Grad_kron2_act (a00 a01 a10 : K) (B : Mat2 K) {U : Mat4 K} (hU : U.IsSymm) :
    let al : Mat4 K := kron2 !![a00, a01; a10, -a00] 1 + kron2 1 B
    (e3Grad U * (-(al.transpose * U) - U * al)).trace = -3 * B.trace * e3G0 U := by
  have hu01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
  have hu02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
  have hu03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
  have hu12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
  have hu13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
  have hu23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
  simp only [e3Grad, e3G0_expand, kron2, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply,
    Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, ite_true, ite_false, Fin.reduceEq,
    hu01, hu02, hu03, hu12, hu13, hu23]
  ring

/-- Characterization of `ker(gammaProj M)`: `Z.beta = 0`, `Z.alpha = A_S ⊗ 1 + 1 ⊗ B`,
and `-Bᵀ + (tr B / 4) I₂ ∈ lieStabGL2 M`. -/
theorem ker_gamma_iff (M : BinaryQuartic K) {Z : Sp8Lie K} (hZgam : Z.gamma = 0) :
    Z ∈ lieStabSp8 (universalForm M) ↔
      Z.beta = 0 ∧
      ∃ (a00 a01 a10 : K) (B : Mat2 K),
        Z.alpha = kron2 !![a00, a01; a10, -a00] 1 + kron2 1 B ∧
        gl2InfAct (-B.transpose + (B.trace / 4) • (1 : Mat2 K)) M = 0 := by
  constructor
  · rintro ⟨μ, hμ⟩
    have hdeg1 : ∀ U : Mat4 K, U.IsSymm →
        (G0 * (-(Z.alpha.transpose * U) - U * Z.alpha)).trace
          + (Z.alpha.trace - μ) * (G0 * U).trace = 0 := fun U hU ↦ by
      have h1 := deriv1_eq_of_poly4 (f := fun _ : Mat4 K ↦ (0 : K)) (U := 0) (V := 0)
        (fun t ↦ (ker_gamma_poly4 M hZgam μ hU hμ t).symm)
      simpa [deriv1] using h1.symm
    have hsym_eq : Z.alpha * G0 + G0 * Z.alpha.transpose = (Z.alpha.trace - μ) • G0 := by
      have htr_all : ∀ U : Mat4 K, U.IsSymm →
          ((Z.alpha * G0 + G0 * Z.alpha.transpose - (Z.alpha.trace - μ) • G0) * U).trace = 0 := by
        intro U hU
        have h1 := hdeg1 U hU
        have ht1 : (G0 * (Z.alpha.transpose * U)).trace = ((G0 * Z.alpha.transpose) * U).trace := by
          rw [Matrix.mul_assoc]
        have ht2 : (G0 * (U * Z.alpha)).trace = ((Z.alpha * G0) * U).trace := by
          calc (G0 * (U * Z.alpha)).trace
              = ((G0 * U) * Z.alpha).trace := by rw [Matrix.mul_assoc]
            _ = (Z.alpha * (G0 * U)).trace := Matrix.trace_mul_comm _ _
            _ = ((Z.alpha * G0) * U).trace := by rw [Matrix.mul_assoc]
        rw [Matrix.sub_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add,
          Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        rw [Matrix.mul_sub, Matrix.mul_neg, Matrix.trace_sub, Matrix.trace_neg, ht1, ht2] at h1
        linear_combination -h1
      set D : Mat4 K := Z.alpha * G0 + G0 * Z.alpha.transpose - (Z.alpha.trace - μ) • G0
      have hDsym : D.IsSymm := by
        show D.transpose = D
        simp only [D, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
          Matrix.transpose_smul, Matrix.transpose_transpose, G0_isSymm.eq]
        abel
      have hD0 : D = 0 := by
        ext i j
        have h := htr_all (symBasis i j) (symBasis_isSymm i j)
        rw [trace_symBasis hDsym i j] at h
        exact h
      exact sub_eq_zero.mp hD0
    have he : ∀ i j : Fin 4, (Z.alpha * G0 + G0 * Z.alpha.transpose : Mat4 K) i j =
        (Z.alpha.trace - μ) * (G0 i j) := fun i j ↦ by
      simpa using congrFun (congrFun hsym_eq i) j
    have e00 := he 0 0; have e01 := he 0 1; have e02 := he 0 2; have e03 := he 0 3
    have e11 := he 1 1; have e12 := he 1 2; have e13 := he 1 3
    have e22 := he 2 2; have e23 := he 2 3; have e33 := he 3 3
    simp only [G0, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.trace, Matrix.diag, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at e00 e01 e02 e03 e11 e12 e13 e22 e23 e33
    let a00 : K := (Z.alpha 0 0 - Z.alpha 2 2) / 2
    let a01 : K := Z.alpha 0 2
    let a10 : K := Z.alpha 2 0
    let B : Mat2 K := !![(Z.alpha 0 0 + Z.alpha 2 2) / 2, Z.alpha 0 1;
                         Z.alpha 1 0, (Z.alpha 1 1 + Z.alpha 3 3) / 2]
    have hdiag : Z.alpha 0 0 + Z.alpha 3 3 = Z.alpha 1 1 + Z.alpha 2 2 := by
      linear_combination e03 + e12
    have h11_eq : Z.alpha 1 1 = a00 + B 1 1 := by
      apply mul_left_cancel₀ (two_ne_zero (α := K))
      simp only [a00, B, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        mul_add, mul_div_cancel₀ _ (two_ne_zero (α := K))]
      linear_combination -hdiag
    have h33_eq : Z.alpha 3 3 = -a00 + B 1 1 := by
      apply mul_left_cancel₀ (two_ne_zero (α := K))
      simp only [a00, B, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        mul_add, mul_neg, mul_div_cancel₀ _ (two_ne_zero (α := K))]
      linear_combination hdiag
    have hα_eq : Z.alpha = kron2 !![a00, a01; a10, -a00] 1 + kron2 1 B := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [kron2, a00, B]; ring
      · simp [kron2, B]
      · simp [kron2, a01]
      · simp [kron2]; linear_combination (1 / 2 : K) * e00
      · simp [kron2, B]
      · simpa [kron2] using h11_eq
      · simp [kron2]; linear_combination -(1 / 2 : K) * e11
      · simp [kron2, a01]; linear_combination e01
      · simp [kron2, a10]
      · simp [kron2]; linear_combination -(1 / 2 : K) * e22
      · simp [kron2, a00, B]; ring
      · simp [kron2, B]; linear_combination e02
      · simp [kron2]; linear_combination (1 / 2 : K) * e33
      · simp [kron2, a10]; linear_combination -e23
      · simp [kron2, B]; linear_combination -e13
      · simpa [kron2] using h33_eq
    have hμ_eq : μ = B 0 0 + B 1 1 := by
      simp only [B, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      linear_combination (1 / 2 : K) * e03 - (1 / 2 : K) * e12
    have hdeg2 : ∀ U : Mat4 K, U.IsSymm →
        (G0 * (-(U * Z.beta * U))).trace
          + (halfWeylGrad M U * (-(Z.alpha.transpose * U) - U * Z.alpha)).trace
          + (Z.alpha.trace - μ) * halfWeylForm M U
          + (Z.beta * U).trace * (G0 * U).trace = 0 := fun U hU ↦ by
      have h2 := deriv2Diag_eq_of_poly4 (f := fun _ : Mat4 K ↦ (0 : K)) (U := 0) (V := 0)
        (fun t ↦ (ker_gamma_poly4 M hZgam μ hU hμ t).symm)
      simp only [deriv2Diag] at h2
      have : 2 * ((G0 * (-(U * Z.beta * U))).trace
          + (halfWeylGrad M U * (-(Z.alpha.transpose * U) - U * Z.alpha)).trace
          + (Z.alpha.trace - μ) * halfWeylForm M U
          + (Z.beta * U).trace * (G0 * U).trace) = 0 := by linear_combination -h2
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    set Beff : Mat2 K := -B.transpose + (B.trace / 4) • (1 : Mat2 K)
    have hquad_eq : ∀ U : Mat4 K, U.IsSymm →
        halfWeylForm (gl2InfAct Beff M) U + oppHalfWeylForm 0 U + ricciForm Z.beta U = 0 := by
      intro U hU
      have h2 := hdeg2 U hU
      have hu01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
      have hu02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
      have hu03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
      have hu12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
      have hu13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
      have hu23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
      have hW_id :
          (halfWeylGrad M U * (-(Z.alpha.transpose * U) - U * Z.alpha)).trace
            + (Z.alpha.trace - μ) * halfWeylForm M U =
          halfWeylForm (gl2InfAct Beff M) U := by
        rw [hα_eq, hμ_eq]
        simp only [Beff, gl2InfAct, halfWeylForm, halfWeylGrad, kron2, Matrix.trace, Matrix.diag,
          Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.sum_univ_four,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.isValue, ite_true, ite_false, Fin.reduceEq,
          hu01, hu02, hu03, hu12, hu13, hu23]
        ring
      have hR_id :
          (G0 * (-(U * Z.beta * U))).trace + (Z.beta * U).trace * (G0 * U).trace =
            ricciForm Z.beta U := by
        simp only [ricciForm, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]; ring
      have hopp : oppHalfWeylForm 0 U = 0 := by simp [oppHalfWeylForm, halfWeylForm]
      rw [hopp, ← hW_id, ← hR_id]; linear_combination h2
    have ⟨hgl2, _, hbeta0⟩ := quad_decomp_unique Z.beta_symm hquad_eq
    exact ⟨hbeta0, a00, a01, a10, B, hα_eq, hgl2⟩
  · rintro ⟨hZbeta, a00, a01, a10, B, hZalpha, hgl2⟩
    refine ⟨B.trace, fun U hU ↦ ?_⟩
    rw [sp8LieAct_universalForm_eq Z M hU, hZgam, hZbeta, hZalpha]
    have hu01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
    have hu02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
    have hu03 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
    have hu12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    have hu13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
    have hu23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
    set Beff : Mat2 K := -B.transpose + (B.trace / 4) • (1 : Mat2 K)
    set al : Mat4 K := kron2 !![a00, a01; a10, -a00] 1 + kron2 1 B
    have htr_al : al.trace = 2 * B.trace := by
      simp only [al, kron2, Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.one_apply,
        Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, ite_true, ite_false, Fin.reduceEq]
      ring
    have hI0 : B.trace * invI M = 0 := by
      have h := gl2InfAct_invI Beff M hgl2
      have htr : Beff.trace = -(B.trace / 2) := by
        simp only [Beff, Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.neg_apply,
          Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
          Fin.sum_univ_two, Fin.isValue, ite_true]
        ring
      rw [htr] at h; linear_combination -2 * h
    have hJ0 : B.trace * invJ M = 0 := by
      have h := gl2InfAct_invJ Beff M hgl2
      have htr : Beff.trace = -(B.trace / 2) := by
        simp only [Beff, Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.neg_apply,
          Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
          Fin.sum_univ_two, Fin.isValue, ite_true]
        ring
      rw [htr] at h; linear_combination -2 * h
    have hHsimp : 0 - al.transpose * U - U * al - U * 0 * U = -(al.transpose * U) - U * al := by
      simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, zero_sub]
    have h1 : (G0 * (-(al.transpose * U) - U * al)).trace + B.trace * (G0 * U).trace = 0 := by
      simp only [al, G0, kron2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply, Fin.sum_univ_four,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, ite_true, ite_false, Fin.reduceEq,
        hu01, hu02, hu03, hu12, hu13, hu23]
      ring
    have h2 : (halfWeylGrad M U * (-(al.transpose * U) - U * al)).trace
        + B.trace * halfWeylForm M U = halfWeylForm (gl2InfAct Beff M) U := by
      simp only [al, Beff, gl2InfAct, halfWeylForm, halfWeylGrad, kron2, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.sum_univ_four,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, ite_true, ite_false, Fin.reduceEq,
        hu01, hu02, hu03, hu12, hu13, hu23]
      ring
    have h3 : (e3Grad U * (-(al.transpose * U) - U * al)).trace = -3 * B.trace * e3G0 U :=
      e3Grad_kron2_act a00 a01 a10 B hU
    have h4 : (U.adjugate * (-(al.transpose * U) - U * al)).trace = -4 * B.trace * U.det := by
      have hA1 : (U.adjugate * (al.transpose * U)).trace = al.trace * U.det := by
        calc (U.adjugate * (al.transpose * U)).trace
            = ((U.adjugate * al.transpose) * U).trace := by rw [Matrix.mul_assoc]
          _ = (U * (U.adjugate * al.transpose)).trace := Matrix.trace_mul_comm _ _
          _ = ((U * U.adjugate) * al.transpose).trace := by rw [Matrix.mul_assoc]
          _ = (U.det • (1 : Mat4 K) * al.transpose).trace := by rw [Matrix.mul_adjugate]
          _ = al.trace * U.det := by
                rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_transpose,
                  smul_eq_mul, mul_comm]
      have hA2 : (U.adjugate * (U * al)).trace = al.trace * U.det := by
        calc (U.adjugate * (U * al)).trace
            = ((U.adjugate * U) * al).trace := by rw [Matrix.mul_assoc]
          _ = (U.det • (1 : Mat4 K) * al).trace := by rw [Matrix.adjugate_mul]
          _ = al.trace * U.det := by
                rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, mul_comm]
      rw [Matrix.mul_sub, Matrix.mul_neg, Matrix.trace_sub, Matrix.trace_neg, hA1, hA2, htr_al]
      ring
    have hW0 : halfWeylForm (gl2InfAct Beff M) U = 0 := by rw [hgl2]; simp [halfWeylForm]
    rw [hHsimp, htr_al, Matrix.zero_mul, Matrix.trace_zero, add_zero, h3, h4,
      affineEval, universalForm_graphFrame M hU, universalAffine]
    rw [hW0] at h2
    linear_combination h1 + h2 + (1 / 2 : K) * e3G0 U * hI0 + 3 * U.det * hJ0

/-- Explicit isomorphism `ker(gammaProj M) ≃ₗ[K] (Fin 3 → K) × lieStabGL2 M`. -/
def kerGammaProjEquiv (M : BinaryQuartic K) :
    LinearMap.ker (gammaProj M) ≃ₗ[K] (Fin 3 → K) × lieStabGL2 M where
  toFun := fun ⟨⟨Z, hZ⟩, hker⟩ ↦
    let a00 := (Z.alpha 0 0 - Z.alpha 2 2) / 2
    let a01 := Z.alpha 0 2
    let a10 := Z.alpha 2 0
    let B : Mat2 K := !![(Z.alpha 0 0 + Z.alpha 2 2) / 2, Z.alpha 0 1;
                         Z.alpha 1 0, (Z.alpha 1 1 + Z.alpha 3 3) / 2]
    (![a00, a01, a10], ⟨-B.transpose + (B.trace / 4) • (1 : Mat2 K), by
      have hgam : Z.gamma = 0 := congrArg (fun x : tangentSpace9 K ↦ x.1) hker
      obtain ⟨_, a00', a01', a10', B', hα, hgl⟩ := (ker_gamma_iff M hgam).mp hZ
      have hBeq : B = B' := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [B, hα, kron2] <;> ring
      rw [hBeq]; exact hgl⟩)
  map_add' := fun ⟨⟨X, _⟩, _⟩ ⟨⟨Y, _⟩, _⟩ ↦ by
    have hadd : ∀ i j : Fin 4, (X + Y).alpha i j = X.alpha i j + Y.alpha i j := fun _ _ ↦ rfl
    apply Prod.ext
    · ext i; fin_cases i
      · simp [hadd]; ring
      · simp [hadd]
      · simp [hadd]
    · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
        simp [hadd, Matrix.trace, Matrix.diag, Fin.sum_univ_two] <;> ring
  map_smul' := fun c ⟨⟨X, _⟩, _⟩ ↦ by
    have hsm : ∀ i j : Fin 4, (c • X).alpha i j = c * X.alpha i j := fun _ _ ↦ rfl
    apply Prod.ext
    · ext i; fin_cases i
      · simp [hsm]; ring
      · simp [hsm]
      · simp [hsm]
    · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
        simp [hsm, Matrix.trace, Matrix.diag, Fin.sum_univ_two] <;> ring
  invFun := fun ⟨v, ⟨Beff, hBeff⟩⟩ ↦
    let B : Mat2 K := -Beff.transpose - (Beff.trace / 2) • (1 : Mat2 K)
    let Z : Sp8Lie K := ⟨kron2 !![v 0, v 1; v 2, -v 0] 1 + kron2 1 B, 0, 0, isSymm_zero, isSymm_zero⟩
    ⟨⟨Z, (ker_gamma_iff M rfl).mpr ⟨rfl, v 0, v 1, v 2, B, rfl, by
      have hB_inv : -B.transpose + (B.trace / 4) • (1 : Mat2 K) = Beff := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [B, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.transpose_apply] <;> ring
      rw [hB_inv]
      change gl2InfAct Beff M = 0 at hBeff
      exact hBeff⟩⟩, rfl⟩
  left_inv := fun ⟨⟨Z, hZ⟩, hker⟩ ↦ by
    have hgam : Z.gamma = 0 := congrArg (fun x : tangentSpace9 K ↦ x.1) hker
    obtain ⟨hbeta, a00', a01', a10', B', hα, _⟩ := (ker_gamma_iff M hgam).mp hZ
    apply Subtype.ext; apply Subtype.ext; apply Sp8Lie.ext
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [hα, kron2, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Function.swap] <;> ring
    · exact hbeta.symm
    · exact hgam.symm
  right_inv := fun ⟨v, ⟨Beff, _⟩⟩ ↦ by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [kron2]
    · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
        simp [kron2, Matrix.trace, Matrix.diag, Fin.sum_univ_two] <;> ring

/-- **Theorem 1.2(iii) (Lie-algebra stabilizer dimension formula):** For every binary quartic `M`
over a field of characteristic zero,
`dim_K stab_{sp(8, K)}(X_M) = 12 + dim_K stab_{gl(2, K)}(M)`. -/
theorem thm_1_2_lie_symmetry_dimension (M : BinaryQuartic K) :
    Module.finrank K (lieStabSp8 (universalForm M)) = 12 + Module.finrank K (lieStabGL2 M) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (gammaProj M)
  have hran : Module.finrank K (LinearMap.range (gammaProj M)) = 9 := by
    rw [LinearMap.range_eq_top.mpr (gammaProj_surjective M), finrank_top, finrank_tangentSpace9]
  have hker : Module.finrank K (LinearMap.ker (gammaProj M)) =
      3 + Module.finrank K (lieStabGL2 M) := by
    rw [(kerGammaProjEquiv M).finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]
  omega

/-! ### Explicit stabilizer dimensions on the six Petrov normal forms: `16, 14, 13, 13, 12, 12` -/

omit [CharZero K] in
theorem finrank_lieStabGL2_O : Module.finrank K (lieStabGL2 (repQuartic .O (0 : K))) = 4 := by
  have htop : lieStabGL2 (repQuartic .O (0 : K)) = ⊤ := by
    rw [eq_top_iff]; intro B _
    change gl2InfAct B (repQuartic .O (0 : K)) = 0
    ext k; fin_cases k <;> simp [gl2InfAct, repQuartic]
  rw [htop, finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]

theorem finrank_lieStabGL2_N : Module.finrank K (lieStabGL2 (repQuartic .N (0 : K))) = 2 := by
  let e : lieStabGL2 (repQuartic .N (0 : K)) ≃ₗ[K] (Fin 2 → K) :=
    { toFun := fun B ↦ ![B.1 1 0, B.1 1 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      invFun := fun v ↦ ⟨!![0, 0; v 0, v 1], by
        change gl2InfAct !![0, 0; v 0, v 1] (repQuartic .N (0 : K)) = 0
        ext k; fin_cases k <;> simp [gl2InfAct, repQuartic]⟩
      left_inv := fun ⟨B, hB⟩ ↦ by
        apply Subtype.ext
        change gl2InfAct B (repQuartic .N (0 : K)) = 0 at hB
        have h0 := congrFun hB 0; have h1 := congrFun hB 1
        simp only [gl2InfAct, repQuartic, Pi.zero_apply, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] at h0 h1
        have hb00 : B 0 0 = 0 := by linear_combination (1 / 4 : K) * h0
        have hb01 : B 0 1 = 0 := by linear_combination h1
        ext i j; fin_cases i <;> fin_cases j <;> simp [hb00, hb01]
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp }
  rw [e.finrank_eq, Module.finrank_fin_fun]

theorem finrank_lieStabGL2_III : Module.finrank K (lieStabGL2 (repQuartic .III (0 : K))) = 1 := by
  let e : lieStabGL2 (repQuartic .III (0 : K)) ≃ₗ[K] (Fin 1 → K) :=
    { toFun := fun B ↦ ![B.1 0 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i; simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i; simp
      invFun := fun v ↦ ⟨!![v 0, 0; 0, -3 * v 0], by
        change gl2InfAct !![v 0, 0; 0, -3 * v 0] (repQuartic .III (0 : K)) = 0
        ext k; fin_cases k <;> simp [gl2InfAct, repQuartic]⟩
      left_inv := fun ⟨B, hB⟩ ↦ by
        apply Subtype.ext
        change gl2InfAct B (repQuartic .III (0 : K)) = 0 at hB
        have h0 := congrFun hB 0; have h1 := congrFun hB 1; have h2 := congrFun hB 2
        simp only [gl2InfAct, repQuartic, Pi.zero_apply, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
        have hb10 : B 1 0 = 0 := by linear_combination (1 / 4 : K) * h0
        have hb01 : B 0 1 = 0 := by linear_combination (1 / 2 : K) * h2
        have hb11 : B 1 1 = -3 * B 0 0 := by linear_combination h1
        ext i j; fin_cases i <;> fin_cases j <;> simp [hb10, hb01, hb11]
      right_inv := fun v ↦ by ext i; fin_cases i; simp }
  rw [e.finrank_eq, Module.finrank_fin_fun]

theorem finrank_lieStabGL2_D : Module.finrank K (lieStabGL2 (repQuartic .D (0 : K))) = 1 := by
  let e : lieStabGL2 (repQuartic .D (0 : K)) ≃ₗ[K] (Fin 1 → K) :=
    { toFun := fun B ↦ ![B.1 0 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i; simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i; simp
      invFun := fun v ↦ ⟨!![v 0, 0; 0, -v 0], by
        change gl2InfAct !![v 0, 0; 0, -v 0] (repQuartic .D (0 : K)) = 0
        ext k; fin_cases k <;> simp [gl2InfAct, repQuartic]⟩
      left_inv := fun ⟨B, hB⟩ ↦ by
        apply Subtype.ext
        change gl2InfAct B (repQuartic .D (0 : K)) = 0 at hB
        have h1 := congrFun hB 1; have h2 := congrFun hB 2; have h3 := congrFun hB 3
        simp only [gl2InfAct, repQuartic, Pi.zero_apply, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
        have hb10 : B 1 0 = 0 := by linear_combination (1 / 3 : K) * h1
        have hb01 : B 0 1 = 0 := by linear_combination (1 / 3 : K) * h3
        have hb11 : B 1 1 = -B 0 0 := by linear_combination (1 / 2 : K) * h2
        ext i j; fin_cases i <;> fin_cases j <;> simp [hb10, hb01, hb11]
      right_inv := fun v ↦ by ext i; fin_cases i; simp }
  rw [e.finrank_eq, Module.finrank_fin_fun]

theorem finrank_lieStabGL2_II : Module.finrank K (lieStabGL2 (repQuartic .II (0 : K))) = 0 := by
  have hbot : lieStabGL2 (repQuartic .II (0 : K)) = ⊥ := by
    rw [eq_bot_iff]; intro B hB
    change gl2InfAct B (repQuartic .II (0 : K)) = 0 at hB
    have h0 := congrFun hB 0; have h1 := congrFun hB 1; have h2 := congrFun hB 2
    have h3 := congrFun hB 3
    simp only [gl2InfAct, repQuartic, Pi.zero_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    have hb00 : B 0 0 = 0 := by linear_combination (1 / 4 : K) * h0
    have hb01 : B 0 1 = 0 := by linear_combination (1 / 3 : K) * h3
    have hb10 : B 1 0 = 0 := by linear_combination (1 / 3 : K) * h1 - (1 / 9 : K) * h3
    have hb11 : B 1 1 = 0 := by linear_combination (1 / 2 : K) * h2 - (1 / 4 : K) * h0
    ext i j; fin_cases i <;> fin_cases j <;> simp [hb00, hb01, hb10, hb11]
  rw [hbot, finrank_bot]

theorem finrank_lieStabGL2_I {μ : K} (hμ1 : μ ≠ 1 / 3) (hμ2 : μ ≠ -(1 / 3)) :
    Module.finrank K (lieStabGL2 (repQuartic .I μ)) = 0 := by
  have hbot : lieStabGL2 (repQuartic .I μ) = ⊥ := by
    rw [eq_bot_iff]; intro B hB
    change gl2InfAct B (repQuartic .I μ) = 0 at hB
    have h0 := congrFun hB 0; have h1 := congrFun hB 1; have h2 := congrFun hB 2
    have h3 := congrFun hB 3; have h4 := congrFun hB 4
    simp only [gl2InfAct, repQuartic, Pi.zero_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
    have hne : (1 - 3 * μ) * (1 + 3 * μ) ≠ 0 :=
      mul_ne_zero (fun h ↦ hμ1 (by linear_combination -h / 3))
        (fun h ↦ hμ2 (by linear_combination h / 3))
    have hb00 : B 0 0 = 0 := by linear_combination (1 / 4 : K) * h0
    have hb11 : B 1 1 = 0 := by linear_combination (1 / 4 : K) * h4
    have h1' : B 0 1 + 3 * μ * B 1 0 = 0 := by linear_combination h1
    have h3' : 3 * μ * B 0 1 + B 1 0 = 0 := by linear_combination h3
    have hb01 : B 0 1 = 0 := by
      have : (1 - 3 * μ) * (1 + 3 * μ) * B 0 1 = 0 := by
        linear_combination h1' - 3 * μ * h3'
      exact (mul_eq_zero.mp this).resolve_left hne
    have hb10 : B 1 0 = 0 := by linear_combination h3' - 3 * μ * hb01
    ext i j; fin_cases i <;> fin_cases j <;> simp [hb00, hb01, hb10, hb11]
  rw [hbot, finrank_bot]

/-- Explicit Lie-algebra stabilizer dimensions `16, 14, 13, 13, 12, 12` for the six Petrov types. -/
theorem lie_symmetry_dims_by_petrov (μ : K) (hμ1 : μ ≠ 1 / 3) (hμ2 : μ ≠ -(1 / 3)) :
    Module.finrank K (lieStabSp8 (universalForm (repQuartic .O (0 : K)))) = 16 ∧
    Module.finrank K (lieStabSp8 (universalForm (repQuartic .N (0 : K)))) = 14 ∧
    Module.finrank K (lieStabSp8 (universalForm (repQuartic .III (0 : K)))) = 13 ∧
    Module.finrank K (lieStabSp8 (universalForm (repQuartic .D (0 : K)))) = 13 ∧
    Module.finrank K (lieStabSp8 (universalForm (repQuartic .II (0 : K)))) = 12 ∧
    Module.finrank K (lieStabSp8 (universalForm (repQuartic .I μ))) = 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [thm_1_2_lie_symmetry_dimension, finrank_lieStabGL2_O]
  · rw [thm_1_2_lie_symmetry_dimension, finrank_lieStabGL2_N]
  · rw [thm_1_2_lie_symmetry_dimension, finrank_lieStabGL2_III]
  · rw [thm_1_2_lie_symmetry_dimension, finrank_lieStabGL2_D]
  · rw [thm_1_2_lie_symmetry_dimension, finrank_lieStabGL2_II]
  · rw [thm_1_2_lie_symmetry_dimension, finrank_lieStabGL2_I hμ1 hμ2]

end LieDimension

end Sma4D
