module

public import Sma4D.Defs
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Spinor calculus, Plücker minor decomposition, and operator `M̂`

Formalizes the algebraic foundations of Sections 2–6:
1. Explicit `4 × 4` determinant and adjugate formulas, null cone of `G₀`, spinor pairings,
   syzygy, and `α`/`β`-pairs (Lemma 3.1).
2. Exact algebraic derivatives `deriv1, deriv2, deriv3` on degree `≤ 4` polynomials.
3. Half-Weyl form `W_M`, opposite chirality `W̃_A`, Ricci form `R_S`, and the exact
   `20 = 5 + 5 + 10` decomposition of quadratic minor forms (Lemmas 3.3 and 3.4).
4. `Sp(8, K)`-invariance of `IsPluckerForm` (Lemma 2.1(ii)) and right-scaling of Plücker forms.
5. Binary-quartic quadratic identity (★) (Lemma 5.1) and Cayley–Hamilton for `M̂` (Lemma 6.1).
-/

@[expose] public section

namespace Sma4D

open Matrix
open scoped BigOperators

/-! ## Explicit `4 × 4` determinant, `G₀`, `τ`, and spinor identities -/

section BasicMatrices

variable {K : Type*} [CommRing K]

/-- Explicit expansion of a `4 × 4` determinant along row 0. -/
theorem det_fin_four (A : Mat4 K) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2)
        - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1)
        + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1))
      - A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2)
        - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
        + A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0))
      + A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1)
        - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
        + A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0))
      - A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)
        - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)
        + A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove, Fin.castSucc_zero, Fin.castSucc_one]
  norm_num [Fin.lt_def]
  ring

@[simp] theorem spinVec_0 (a a' : Vec2 K) : spinVec a a' 0 = a 0 * a' 0 := rfl
@[simp] theorem spinVec_1 (a a' : Vec2 K) : spinVec a a' 1 = a 0 * a' 1 := rfl
@[simp] theorem spinVec_2 (a a' : Vec2 K) : spinVec a a' 2 = a 1 * a' 0 := rfl
@[simp] theorem spinVec_3 (a a' : Vec2 K) : spinVec a a' 3 = a 1 * a' 1 := rfl

theorem G0_isSymm : (G0 : Mat4 K).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem G0_mul_self : (G0 : Mat4 K) * G0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [G0, Matrix.mul_apply, Fin.sum_univ_four]

theorem G0_det : (G0 : Mat4 K).det = 1 := by
  simp [det_fin_four, G0]

theorem tauSwap_isSymm : (tauSwap : Mat4 K).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem tauSwap_mul_self : (tauSwap : Mat4 K) * tauSwap = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tauSwap, Matrix.mul_apply, Fin.sum_univ_four]

theorem tauSwap_det : (tauSwap : Mat4 K).det = -1 := by
  simp [det_fin_four, tauSwap]

theorem tauSwap_G0 : (tauSwap : Mat4 K).transpose * G0 * tauSwap = G0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tauSwap, G0, Matrix.mul_apply, Fin.sum_univ_four]

theorem G0_trace_mul (U : Mat4 K) : (G0 * U).trace = U 3 0 - U 2 1 - U 1 2 + U 0 3 := by
  simp [G0, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]; ring

theorem G0_trace_mul_symm {U : Mat4 K} (hU : U.IsSymm) :
    (G0 * U).trace = 2 * (U 0 3 - U 1 2) := by
  have h30 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
  have h21 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
  rw [G0_trace_mul, h30, h21]; ring

theorem gDot_G0 (x y : Vec4 K) :
    gDot G0 x y = x 0 * y 3 - x 1 * y 2 - x 2 * y 1 + x 3 * y 0 := by
  simp [gDot, G0, Fin.sum_univ_four]; ring

theorem gDot_symm {G : Mat4 K} (hG : G.IsSymm) (x y : Vec4 K) : gDot G x y = gDot G y x := by
  simp only [gDot]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : G j i = G i j := congrFun (congrFun hG i) j
  rw [hij]; ring

/-- **Lemma 3.1(i):** `⟨a ⊗ a', b ⊗ b'⟩_{G₀} = (a · b)(a' · b')`. -/
theorem gDot_spinVec (a a' b b' : Vec2 K) :
    gDot G0 (spinVec a a') (spinVec b b') = spDot a b * spDot a' b' := by
  simp [gDot_G0, spDot]; ring

theorem spDot_self (a : Vec2 K) : spDot a a = 0 := by
  simp only [spDot]; ring

theorem gDot_spinVec_self (a a' : Vec2 K) :
    gDot G0 (spinVec a a') (spinVec a a') = 0 := by
  rw [gDot_spinVec, spDot_self, zero_mul]

/-- **Lemma 3.1(iv):** Plücker syzygy `(a · b) c + (b · c) a + (c · a) b = 0` on `K²`. -/
theorem spDot_syzygy (a b c : Vec2 K) (i : Fin 2) :
    spDot a b * c i + spDot b c * a i + spDot c a * b i = 0 := by
  fin_cases i <;> simp [spDot] <;> ring

/-- Auxiliary vector `w` on an `α`-pair `(a ⊗ b', a ⊗ c')` and `z = d ⊗ e'`. -/
theorem wVec_alpha_pair (a d b' c' e' : Vec2 K) :
    wVec G0 (spinVec a b') (spinVec a c') (spinVec d e') =
      (-(spDot a d * spDot b' c')) • spinVec a e' := by
  ext i
  fin_cases i <;> simp [wVec, gDot_spinVec, spDot] <;> ring

/-- Explicit expansion of `oppHalfWeylForm A U`. -/
theorem oppHalfWeylForm_expand (A : BinaryQuartic K) (U : Mat4 K) :
    oppHalfWeylForm A U =
      A 0 * (U 0 0 * U 1 1 - U 0 1 * U 1 0)
      + 2 * A 1 * (U 0 0 * U 1 3 + U 0 2 * U 1 1 - U 0 1 * U 0 3 - U 0 1 * U 2 1)
      + A 2 * (U 0 0 * U 3 3 + 4 * U 0 2 * U 1 3 + U 2 2 * U 1 1
          - 2 * U 0 1 * U 2 3 - (U 0 3 + U 2 1) ^ 2)
      + 2 * A 3 * (U 0 2 * U 3 3 + U 2 2 * U 1 3 - U 2 3 * (U 0 3 + U 2 1))
      + A 4 * (U 2 2 * U 3 3 - U 2 3 * U 3 2) := by
  have h : ∀ i j : Fin 4, ((tauSwap (K := K)).transpose * U * tauSwap (K := K)) i j =
      U (if i = 1 then 2 else if i = 2 then 1 else i)
        (if j = 1 then 2 else if j = 2 then 1 else j) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [tauSwap, Matrix.mul_apply, Fin.sum_univ_four]
  simp only [oppHalfWeylForm, halfWeylForm, h]
  norm_num

/-- Explicit expansion of `quarticPolar M p q r s`. -/
theorem quarticPolar_expand (M : BinaryQuartic K) (p q r s : Vec2 K) :
    quarticPolar M p q r s =
      M 0 * (p 0 * q 0 * r 0 * s 0)
      + M 1 * (p 0 * q 0 * r 0 * s 1 + p 0 * q 0 * r 1 * s 0
          + p 0 * q 1 * r 0 * s 0 + p 1 * q 0 * r 0 * s 0)
      + M 2 * (p 0 * q 0 * r 1 * s 1 + p 0 * q 1 * r 0 * s 1 + p 0 * q 1 * r 1 * s 0
          + p 1 * q 0 * r 0 * s 1 + p 1 * q 0 * r 1 * s 0 + p 1 * q 1 * r 0 * s 0)
      + M 3 * (p 0 * q 1 * r 1 * s 1 + p 1 * q 0 * r 1 * s 1
          + p 1 * q 1 * r 0 * s 1 + p 1 * q 1 * r 1 * s 0)
      + M 4 * (p 1 * q 1 * r 1 * s 1) := by
  simp only [quarticPolar, Fin.sum_univ_two]
  have h0 : (⟨(0 : Fin 2).val + (0 : Fin 2).val + (0 : Fin 2).val + (0 : Fin 2).val, by omega⟩ : Fin 5) = 0 := rfl
  have h1a : (⟨(0 : Fin 2).val + (0 : Fin 2).val + (0 : Fin 2).val + (1 : Fin 2).val, by omega⟩ : Fin 5) = 1 := rfl
  have h1b : (⟨(0 : Fin 2).val + (0 : Fin 2).val + (1 : Fin 2).val + (0 : Fin 2).val, by omega⟩ : Fin 5) = 1 := rfl
  have h1c : (⟨(0 : Fin 2).val + (1 : Fin 2).val + (0 : Fin 2).val + (0 : Fin 2).val, by omega⟩ : Fin 5) = 1 := rfl
  have h1d : (⟨(1 : Fin 2).val + (0 : Fin 2).val + (0 : Fin 2).val + (0 : Fin 2).val, by omega⟩ : Fin 5) = 1 := rfl
  have h2a : (⟨(0 : Fin 2).val + (0 : Fin 2).val + (1 : Fin 2).val + (1 : Fin 2).val, by omega⟩ : Fin 5) = 2 := rfl
  have h2b : (⟨(0 : Fin 2).val + (1 : Fin 2).val + (0 : Fin 2).val + (1 : Fin 2).val, by omega⟩ : Fin 5) = 2 := rfl
  have h2c : (⟨(0 : Fin 2).val + (1 : Fin 2).val + (1 : Fin 2).val + (0 : Fin 2).val, by omega⟩ : Fin 5) = 2 := rfl
  have h2d : (⟨(1 : Fin 2).val + (0 : Fin 2).val + (0 : Fin 2).val + (1 : Fin 2).val, by omega⟩ : Fin 5) = 2 := rfl
  have h2e : (⟨(1 : Fin 2).val + (0 : Fin 2).val + (1 : Fin 2).val + (0 : Fin 2).val, by omega⟩ : Fin 5) = 2 := rfl
  have h2f : (⟨(1 : Fin 2).val + (1 : Fin 2).val + (0 : Fin 2).val + (0 : Fin 2).val, by omega⟩ : Fin 5) = 2 := rfl
  have h3a : (⟨(0 : Fin 2).val + (1 : Fin 2).val + (1 : Fin 2).val + (1 : Fin 2).val, by omega⟩ : Fin 5) = 3 := rfl
  have h3b : (⟨(1 : Fin 2).val + (0 : Fin 2).val + (1 : Fin 2).val + (1 : Fin 2).val, by omega⟩ : Fin 5) = 3 := rfl
  have h3c : (⟨(1 : Fin 2).val + (1 : Fin 2).val + (0 : Fin 2).val + (1 : Fin 2).val, by omega⟩ : Fin 5) = 3 := rfl
  have h3d : (⟨(1 : Fin 2).val + (1 : Fin 2).val + (1 : Fin 2).val + (0 : Fin 2).val, by omega⟩ : Fin 5) = 3 := rfl
  have h4 : (⟨(1 : Fin 2).val + (1 : Fin 2).val + (1 : Fin 2).val + (1 : Fin 2).val, by omega⟩ : Fin 5) = 4 := rfl
  simp only [h0, h1a, h1b, h1c, h1d, h2a, h2b, h2c, h2d, h2e, h2f, h3a, h3b, h3c, h3d, h4]
  ring

theorem quarticPolar_diag (M : BinaryQuartic K) (v : Vec2 K) :
    quarticPolar M v v v v = quarticEval M v := by
  rw [quarticPolar_expand, quarticEval]; ring

/-- Explicit formula for `e3G0 U = tr(G₀ adj U)` on any `4 × 4` matrix `U`. -/
theorem e3G0_expand (U : Mat4 K) :
    e3G0 U =
      -(U 0 1 * (U 1 2 * U 2 3 - U 1 3 * U 2 2)
        - U 0 2 * (U 1 1 * U 2 3 - U 1 3 * U 2 1)
        + U 0 3 * (U 1 1 * U 2 2 - U 1 2 * U 2 1))
      + (U 0 0 * (U 2 1 * U 3 3 - U 2 3 * U 3 1)
        - U 0 1 * (U 2 0 * U 3 3 - U 2 3 * U 3 0)
        + U 0 3 * (U 2 0 * U 3 1 - U 2 1 * U 3 0))
      + (U 0 0 * (U 1 2 * U 3 3 - U 1 3 * U 3 2)
        - U 0 2 * (U 1 0 * U 3 3 - U 1 3 * U 3 0)
        + U 0 3 * (U 1 0 * U 3 2 - U 1 2 * U 3 0))
      - (U 1 0 * (U 2 1 * U 3 2 - U 2 2 * U 3 1)
        - U 1 1 * (U 2 0 * U 3 2 - U 2 2 * U 3 0)
        + U 1 2 * (U 2 0 * U 3 1 - U 2 1 * U 3 0)) := by
  simp only [e3G0, G0_trace_mul, Matrix.adjugate_apply, Matrix.updateRow_apply, det_fin_four,
    Pi.single_apply, Fin.isValue]
  norm_num
  ring

theorem MhatMat_trace (M : BinaryQuartic K) : (MhatMat M).trace = 0 := by
  simp [MhatMat, Matrix.trace, Matrix.diag, Fin.sum_univ_three]; ring

theorem MhatMat_sq_trace (M : BinaryQuartic K) : (MhatMat M * MhatMat M).trace = 2 * invI M := by
  simp [MhatMat, invI, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]; ring

theorem MhatMat_det (M : BinaryQuartic K) : (MhatMat M).det = 2 * invJ M := by
  simp [MhatMat, invJ, Matrix.det_fin_three]; ring

theorem MhatMat_cayley_hamilton (M : BinaryQuartic K) :
    MhatMat M * MhatMat M * MhatMat M = invI M • MhatMat M + (2 * invJ M) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MhatMat, invI, invJ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem MhatOp_cayley_hamilton (M : BinaryQuartic K) {κ : Mat2 K} (hκ : κ.IsSymm) :
    MhatOp M (MhatOp M (MhatOp M κ)) = invI M • MhatOp M κ + (2 * invJ M) • κ := by
  have h10 : κ 1 0 = κ 0 1 := congrFun (congrFun hκ 0) 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MhatOp, mMat, invI, invJ, Matrix.adjugate_fin_two, h10] <;> ring

theorem halfWeylForm_smul (M : BinaryQuartic K) (t : K) (U : Mat4 K) :
    halfWeylForm M (t • U) = t ^ 2 * halfWeylForm M U := by
  simp only [halfWeylForm, Matrix.smul_apply, smul_eq_mul]; ring

theorem oppHalfWeylForm_smul (A : BinaryQuartic K) (t : K) (U : Mat4 K) :
    oppHalfWeylForm A (t • U) = t ^ 2 * oppHalfWeylForm A U := by
  simp only [oppHalfWeylForm, Matrix.mul_smul, Matrix.smul_mul, halfWeylForm_smul]

theorem ricciForm_smul (S : Mat4 K) (t : K) (U : Mat4 K) :
    ricciForm S (t • U) = t ^ 2 * ricciForm S U := by
  simp only [ricciForm, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring

theorem trace_adjugate_smul (C : Mat4 K) (t : K) (U : Mat4 K) :
    (C * (t • U).adjugate).trace = t ^ 3 * (C * U.adjugate).trace := by
  rw [Matrix.adjugate_smul, Fintype.card_fin, show (4 : ℕ) - 1 = 3 by rfl,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem det_smul_four (t : K) (U : Mat4 K) : (t • U).det = t ^ 4 * U.det := by
  rw [Matrix.det_smul, Fintype.card_fin]

theorem halfWeylForm_rankOne (M : BinaryQuartic K) (x : Vec4 K) :
    halfWeylForm M (rankOne x) = 0 := by
  simp only [halfWeylForm, rankOne, Matrix.of_apply]; ring

theorem oppHalfWeylForm_rankOne (A : BinaryQuartic K) (x : Vec4 K) :
    oppHalfWeylForm A (rankOne x) = 0 := by
  simp only [oppHalfWeylForm_expand, rankOne, Matrix.of_apply]; ring

end BasicMatrices

section NullConeField

variable {K : Type*} [Field K] [CharZero K]

/-- **Lemma 3.1(ii):** A vector `x ∈ K⁴` is `G₀`-null iff it is decomposable `x = a ⊗ a'`. -/
theorem gDot_G0_self_eq_zero_iff (x : Vec4 K) :
    gDot G0 x x = 0 ↔ ∃ a a' : Vec2 K, x = spinVec a a' := by
  constructor
  · intro hx
    have hdet : x 0 * x 3 - x 1 * x 2 = 0 := by
      have h2 : 2 * (x 0 * x 3 - x 1 * x 2) = 0 := by
        rw [← hx, gDot_G0]; ring
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    by_cases h0 : x 0 ≠ 0
    · refine ⟨![1, x 2 / x 0], ![x 0, x 1], ?_⟩
      ext i; fin_cases i <;> simp [spinVec]
      · field_simp [h0]
      · field_simp [h0]; linear_combination hdet
    · push Not at h0
      by_cases h1 : x 1 ≠ 0
      · refine ⟨![1, x 3 / x 1], ![0, x 1], ?_⟩
        ext i; fin_cases i <;> simp [spinVec, h0]
        · have : x 1 * x 2 = 0 := by linear_combination -hdet + x 3 * h0
          exact (mul_eq_zero.mp this).resolve_left h1
        · field_simp [h1]
      · push Not at h1
        refine ⟨![0, 1], ![x 2, x 3], ?_⟩
        ext i; fin_cases i <;> simp [spinVec, h0, h1]
  · rintro ⟨a, a', rfl⟩
    exact gDot_spinVec_self a a'

end NullConeField

/-! ## Exact algebraic derivatives on polynomials of degree `≤ 4` -/

section Derivatives

variable {K : Type*} [Field K] [CharZero K]

theorem deriv1_add (f g : Mat4 K → K) (U V : Mat4 K) :
    deriv1 (fun W ↦ f W + g W) U V = deriv1 f U V + deriv1 g U V := by
  simp only [deriv1]; ring

theorem deriv1_sub (f g : Mat4 K → K) (U V : Mat4 K) :
    deriv1 (fun W ↦ f W - g W) U V = deriv1 f U V - deriv1 g U V := by
  simp only [deriv1]; ring

theorem deriv1_smul (c : K) (f : Mat4 K → K) (U V : Mat4 K) :
    deriv1 (fun W ↦ c * f W) U V = c * deriv1 f U V := by
  simp only [deriv1]; ring

theorem deriv1_const (c : K) (U V : Mat4 K) :
    deriv1 (fun _ ↦ c) U V = 0 := by
  simp only [deriv1]; ring

theorem deriv2Diag_add (f g : Mat4 K → K) (U V : Mat4 K) :
    deriv2Diag (fun W ↦ f W + g W) U V = deriv2Diag f U V + deriv2Diag g U V := by
  simp only [deriv2Diag]; ring

theorem deriv2Diag_smul (c : K) (f : Mat4 K → K) (U V : Mat4 K) :
    deriv2Diag (fun W ↦ c * f W) U V = c * deriv2Diag f U V := by
  simp only [deriv2Diag]; ring

theorem deriv2_add (f g : Mat4 K → K) (U A B : Mat4 K) :
    deriv2 (fun W ↦ f W + g W) U A B = deriv2 f U A B + deriv2 g U A B := by
  simp only [deriv2, deriv2Diag_add]; ring

theorem deriv2_sub (f g : Mat4 K → K) (U A B : Mat4 K) :
    deriv2 (fun W ↦ f W - g W) U A B = deriv2 f U A B - deriv2 g U A B := by
  simp only [deriv2, deriv2Diag]; ring

theorem deriv2_smul (c : K) (f : Mat4 K → K) (U A B : Mat4 K) :
    deriv2 (fun W ↦ c * f W) U A B = c * deriv2 f U A B := by
  simp only [deriv2, deriv2Diag_smul]; ring

theorem deriv2_const (c : K) (U A B : Mat4 K) :
    deriv2 (fun _ ↦ c) U A B = 0 := by
  simp only [deriv2, deriv2Diag]; ring

theorem deriv3Diag_add (f g : Mat4 K → K) (U V : Mat4 K) :
    deriv3Diag (fun W ↦ f W + g W) U V = deriv3Diag f U V + deriv3Diag g U V := by
  simp only [deriv3Diag]; ring

theorem deriv3Diag_smul (c : K) (f : Mat4 K → K) (U V : Mat4 K) :
    deriv3Diag (fun W ↦ c * f W) U V = c * deriv3Diag f U V := by
  simp only [deriv3Diag]; ring

theorem deriv3_add (f g : Mat4 K → K) (U A B C : Mat4 K) :
    deriv3 (fun W ↦ f W + g W) U A B C = deriv3 f U A B C + deriv3 g U A B C := by
  simp only [deriv3, deriv3Diag_add]; ring

theorem deriv3_sub (f g : Mat4 K → K) (U A B C : Mat4 K) :
    deriv3 (fun W ↦ f W - g W) U A B C = deriv3 f U A B C - deriv3 g U A B C := by
  simp only [deriv3, deriv3Diag]; ring

theorem deriv3_smul (c : K) (f : Mat4 K → K) (U A B C : Mat4 K) :
    deriv3 (fun W ↦ c * f W) U A B C = c * deriv3 f U A B C := by
  simp only [deriv3, deriv3Diag_smul]; ring

theorem deriv3_const (c : K) (U A B C : Mat4 K) :
    deriv3 (fun _ ↦ c) U A B C = 0 := by
  simp only [deriv3, deriv3Diag]; ring

theorem deriv1_eq_of_poly4 {f : Mat4 K → K} {U V : Mat4 K} {c₀ c₁ c₂ c₃ c₄ : K}
    (h : ∀ t : K, f (U + t • V) = c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4) :
    deriv1 f U V = c₁ := by
  have hm2 : U - (2 : K) • V = U + (-2 : K) • V := by rw [neg_smul, sub_eq_add_neg]
  have hm1 : U - V = U + (-1 : K) • V := by rw [neg_one_smul, sub_eq_add_neg]
  have hp1 : U + V = U + (1 : K) • V := by rw [one_smul]
  simp only [deriv1, hm2, hm1, hp1, h]
  ring

theorem deriv2Diag_eq_of_poly4 {f : Mat4 K → K} {U V : Mat4 K} {c₀ c₁ c₂ c₃ c₄ : K}
    (h : ∀ t : K, f (U + t • V) = c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4) :
    deriv2Diag f U V = 2 * c₂ := by
  have hm2 : U - (2 : K) • V = U + (-2 : K) • V := by rw [neg_smul, sub_eq_add_neg]
  have hm1 : U - V = U + (-1 : K) • V := by rw [neg_one_smul, sub_eq_add_neg]
  have hp1 : U + V = U + (1 : K) • V := by rw [one_smul]
  have h0 : f U = c₀ := by
    have := h 0; rw [zero_smul, add_zero] at this; linear_combination this
  simp only [deriv2Diag, hm2, hm1, hp1, h, h0]
  ring

theorem deriv3Diag_eq_of_poly4 {f : Mat4 K → K} {U V : Mat4 K} {c₀ c₁ c₂ c₃ c₄ : K}
    (h : ∀ t : K, f (U + t • V) = c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4) :
    deriv3Diag f U V = 6 * c₃ := by
  have hm2 : U - (2 : K) • V = U + (-2 : K) • V := by rw [neg_smul, sub_eq_add_neg]
  have hm1 : U - V = U + (-1 : K) • V := by rw [neg_one_smul, sub_eq_add_neg]
  have hp1 : U + V = U + (1 : K) • V := by rw [one_smul]
  simp only [deriv3Diag, hm2, hm1, hp1, h]
  ring

theorem deriv1_zero_of_homog1 {f : Mat4 K → K} (hf : ∀ (t : K) (V : Mat4 K), f (t • V) = t * f V)
    (V : Mat4 K) : deriv1 f 0 V = f V :=
  deriv1_eq_of_poly4 (c₀ := 0) (c₁ := f V) (c₂ := 0) (c₃ := 0) (c₄ := 0)
    (fun t ↦ by rw [zero_add, hf]; ring)

theorem deriv2_zero_of_homog1 {f : Mat4 K → K} (hf : ∀ (t : K) (V : Mat4 K), f (t • V) = t * f V)
    (A B : Mat4 K) : deriv2 f 0 A B = 0 := by
  have hdiag : ∀ V, deriv2Diag f 0 V = 0 := fun V ↦ by
    have := deriv2Diag_eq_of_poly4 (f := f) (U := 0) (V := V)
      (c₀ := 0) (c₁ := f V) (c₂ := 0) (c₃ := 0) (c₄ := 0)
      (fun t ↦ by rw [zero_add, hf]; ring)
    simpa using this
  simp [deriv2, hdiag]

theorem deriv3_zero_of_homog1 {f : Mat4 K → K} (hf : ∀ (t : K) (V : Mat4 K), f (t • V) = t * f V)
    (A B C : Mat4 K) : deriv3 f 0 A B C = 0 := by
  have hdiag : ∀ V, deriv3Diag f 0 V = 0 := fun V ↦ by
    have := deriv3Diag_eq_of_poly4 (f := f) (U := 0) (V := V)
      (c₀ := 0) (c₁ := f V) (c₂ := 0) (c₃ := 0) (c₄ := 0)
      (fun t ↦ by rw [zero_add, hf]; ring)
    simpa using this
  simp [deriv3, hdiag]

theorem deriv1_zero_of_homog2 {f : Mat4 K → K} (hf : ∀ (t : K) (V : Mat4 K), f (t • V) = t ^ 2 * f V)
    (V : Mat4 K) : deriv1 f 0 V = 0 :=
  deriv1_eq_of_poly4 (c₀ := 0) (c₁ := 0) (c₂ := f V) (c₃ := 0) (c₄ := 0)
    (fun t ↦ by rw [zero_add, hf]; ring)

theorem deriv2_zero_of_homog2 {f : Mat4 K → K} (hf : ∀ (t : K) (V : Mat4 K), f (t • V) = t ^ 2 * f V)
    (A B : Mat4 K) : deriv2 f 0 A B = f (A + B) - f A - f B := by
  have hdiag : ∀ V, deriv2Diag f 0 V = 2 * f V := fun V ↦
    deriv2Diag_eq_of_poly4 (c₀ := 0) (c₁ := 0) (c₂ := f V) (c₃ := 0) (c₄ := 0)
      (fun t ↦ by rw [zero_add, hf]; ring)
  simp only [deriv2, hdiag]; ring

theorem deriv3_zero_of_homog2 {f : Mat4 K → K} (hf : ∀ (t : K) (V : Mat4 K), f (t • V) = t ^ 2 * f V)
    (A B C : Mat4 K) : deriv3 f 0 A B C = 0 := by
  have hdiag : ∀ V, deriv3Diag f 0 V = 0 := fun V ↦ by
    have := deriv3Diag_eq_of_poly4 (f := f) (U := 0) (V := V)
      (c₀ := 0) (c₁ := 0) (c₂ := f V) (c₃ := 0) (c₄ := 0)
      (fun t ↦ by rw [zero_add, hf]; ring)
    simpa using this
  simp [deriv3, hdiag]

theorem deriv1_zero_of_homog3 {f : Mat4 K → K} (hf : ∀ (t : K) (V : Mat4 K), f (t • V) = t ^ 3 * f V)
    (V : Mat4 K) : deriv1 f 0 V = 0 :=
  deriv1_eq_of_poly4 (c₀ := 0) (c₁ := 0) (c₂ := 0) (c₃ := f V) (c₄ := 0)
    (fun t ↦ by rw [zero_add, hf]; ring)

theorem deriv2_zero_of_homog3 {f : Mat4 K → K} (hf : ∀ (t : K) (V : Mat4 K), f (t • V) = t ^ 3 * f V)
    (A B : Mat4 K) : deriv2 f 0 A B = 0 := by
  have hdiag : ∀ V, deriv2Diag f 0 V = 0 := fun V ↦ by
    have := deriv2Diag_eq_of_poly4 (f := f) (U := 0) (V := V)
      (c₀ := 0) (c₁ := 0) (c₂ := 0) (c₃ := f V) (c₄ := 0)
      (fun t ↦ by rw [zero_add, hf]; ring)
    simpa using this
  simp [deriv2, hdiag]

theorem deriv3_zero_of_homog3 {f : Mat4 K → K} (hf : ∀ (t : K) (V : Mat4 K), f (t • V) = t ^ 3 * f V)
    (A B C : Mat4 K) :
    deriv3 f 0 A B C =
      f (A + B + C) - f (A + B) - f (A + C) - f (B + C) + f A + f B + f C := by
  have hdiag : ∀ V, deriv3Diag f 0 V = 6 * f V := fun V ↦
    deriv3Diag_eq_of_poly4 (c₀ := 0) (c₁ := 0) (c₂ := 0) (c₃ := f V) (c₄ := 0)
      (fun t ↦ by rw [zero_add, hf]; ring)
  simp only [deriv3, hdiag]; ring

theorem deriv1_zero_of_homog4 {f : Mat4 K → K} (hf : ∀ (t : K) (V : Mat4 K), f (t • V) = t ^ 4 * f V)
    (V : Mat4 K) : deriv1 f 0 V = 0 :=
  deriv1_eq_of_poly4 (c₀ := 0) (c₁ := 0) (c₂ := 0) (c₃ := 0) (c₄ := f V)
    (fun t ↦ by rw [zero_add, hf]; ring)

theorem deriv2_zero_of_homog4 {f : Mat4 K → K} (hf : ∀ (t : K) (V : Mat4 K), f (t • V) = t ^ 4 * f V)
    (A B : Mat4 K) : deriv2 f 0 A B = 0 := by
  have hdiag : ∀ V, deriv2Diag f 0 V = 0 := fun V ↦ by
    have := deriv2Diag_eq_of_poly4 (f := f) (U := 0) (V := V)
      (c₀ := 0) (c₁ := 0) (c₂ := 0) (c₃ := 0) (c₄ := f V)
      (fun t ↦ by rw [zero_add, hf]; ring)
    simpa using this
  simp [deriv2, hdiag]

theorem deriv3_zero_of_homog4 {f : Mat4 K → K} (hf : ∀ (t : K) (V : Mat4 K), f (t • V) = t ^ 4 * f V)
    (A B C : Mat4 K) : deriv3 f 0 A B C = 0 := by
  have hdiag : ∀ V, deriv3Diag f 0 V = 0 := fun V ↦ by
    have := deriv3Diag_eq_of_poly4 (f := f) (U := 0) (V := V)
      (c₀ := 0) (c₁ := 0) (c₂ := 0) (c₃ := 0) (c₄ := f V)
      (fun t ↦ by rw [zero_add, hf]; ring)
    simpa using this
  simp [deriv3, hdiag]

theorem trace_symBasis {G : Mat4 K} (hG : G.IsSymm) (i j : Fin 4) :
    (G * symBasis i j).trace = G i j := by
  have hji : G j i = G i j := congrFun (congrFun hG i) j
  simp only [symBasis, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add,
    smul_eq_mul]
  have htr : ∀ a b : Fin 4, (G * Matrix.single a b (1 : K)).trace = G b a := fun a b ↦ by
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_four]
  rw [htr i j, htr j i, hji]; ring

theorem symbolMat_trace_linear {G : Mat4 K} (hG : G.IsSymm) :
    symbolMat (fun U ↦ (G * U).trace) 0 = G := by
  ext i j
  simp only [symbolMat, Matrix.of_apply]
  rw [deriv1_zero_of_homog1 (fun t V ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])]
  exact trace_symBasis hG i j

theorem symbolMat_add (f g : Mat4 K → K) (U : Mat4 K) :
    symbolMat (fun W ↦ f W + g W) U = symbolMat f U + symbolMat g U := by
  ext i j; simp [symbolMat, deriv1_add]

theorem symbolMat_smul (c : K) (f : Mat4 K → K) (U : Mat4 K) :
    symbolMat (fun W ↦ c * f W) U = c • symbolMat f U := by
  ext i j; simp [symbolMat, deriv1_smul]

end Derivatives

theorem symbolMat_isSymm {K : Type*} [Field K] (f : Mat4 K → K) (U : Mat4 K) :
    (symbolMat f U).IsSymm := by
  ext i j
  have hsym : symBasis (K := K) j i = symBasis i j := by
    simp only [symBasis, add_comm]
  simp only [Matrix.transpose_apply, symbolMat, Matrix.of_apply, hsym]

/-! ## Explicit evaluations of `W_M`, `W̃_A`, `R_S`, `e3G0`, and Lemma 3.4 -/

section MinorForms

variable {K : Type*} [Field K] [CharZero K]

/-- **Lemma 3.3(iii):** `h(a ⊗ a', b ⊗ b') = (a · b)² M(a', a', b', b')` for `W_M`. -/
theorem deriv2_halfWeylForm_spinVec (M : BinaryQuartic K) (a a' b b' : Vec2 K) :
    deriv2 (halfWeylForm M) 0 (rankOne (spinVec a a')) (rankOne (spinVec b b')) =
      (spDot a b) ^ 2 * quarticPolar M a' a' b' b' := by
  rw [deriv2_zero_of_homog2 (halfWeylForm_smul M), halfWeylForm_rankOne, halfWeylForm_rankOne,
    quarticPolar_expand]
  simp only [halfWeylForm, Matrix.add_apply, rankOne, Matrix.of_apply, spinVec_0, spinVec_1,
    spinVec_2, spinVec_3, spDot]
  ring

/-- **Lemma 3.3(iii):** `H(x ⊙ y, z zᵀ) = (a · c)(b · c) M(a', b', c', c')` for `W_M`. -/
theorem deriv2_halfWeylForm_symOuter_spinVec (M : BinaryQuartic K) (a a' b b' c c' : Vec2 K) :
    deriv2 (halfWeylForm M) 0 (symOuter (spinVec a a') (spinVec b b')) (rankOne (spinVec c c')) =
      spDot a c * spDot b c * quarticPolar M a' b' c' c' := by
  rw [deriv2_zero_of_homog2 (halfWeylForm_smul M), halfWeylForm_rankOne, quarticPolar_expand]
  simp only [halfWeylForm, Matrix.add_apply, symOuter, rankOne, Matrix.of_apply, spinVec_0,
    spinVec_1, spinVec_2, spinVec_3, spDot]
  ring

/-- `W̃_A` on an `α`-pair `(a ⊗ b', a ⊗ c')` equals `(b' · c')² A(a)`. -/
theorem deriv2_oppHalfWeylForm_alpha (A : BinaryQuartic K) (a b' c' : Vec2 K) :
    deriv2 (oppHalfWeylForm A) 0 (rankOne (spinVec a b')) (rankOne (spinVec a c')) =
      (spDot b' c') ^ 2 * quarticEval A a := by
  rw [deriv2_zero_of_homog2 (oppHalfWeylForm_smul A), oppHalfWeylForm_rankOne, oppHalfWeylForm_rankOne]
  simp only [oppHalfWeylForm_expand, rankOne, Matrix.add_apply, Matrix.of_apply, spinVec_0,
    spinVec_1, spinVec_2, spinVec_3, spDot, quarticEval]
  ring

/-- `W̃_A` vanishes on every `β`-pair `(a ⊗ c', b ⊗ c')`. -/
theorem deriv2_oppHalfWeylForm_beta (A : BinaryQuartic K) (a b c' : Vec2 K) :
    deriv2 (oppHalfWeylForm A) 0 (rankOne (spinVec a c')) (rankOne (spinVec b c')) = 0 := by
  rw [deriv2_zero_of_homog2 (oppHalfWeylForm_smul A), oppHalfWeylForm_rankOne, oppHalfWeylForm_rankOne]
  simp only [oppHalfWeylForm_expand, rankOne, Matrix.add_apply, Matrix.of_apply, spinVec_0,
    spinVec_1, spinVec_2, spinVec_3]
  ring

/-- `W_M` vanishes on every `α`-pair `(a ⊗ b', a ⊗ c')`. -/
theorem deriv2_halfWeylForm_alpha (M : BinaryQuartic K) (a b' c' : Vec2 K) :
    deriv2 (halfWeylForm M) 0 (rankOne (spinVec a b')) (rankOne (spinVec a c')) = 0 := by
  rw [deriv2_halfWeylForm_spinVec, spDot_self]; ring

/-- `W_M` on a `β`-pair `(a ⊗ c', b ⊗ c')` equals `(a · b)² M(c')`. -/
theorem deriv2_halfWeylForm_beta (M : BinaryQuartic K) (a b c' : Vec2 K) :
    deriv2 (halfWeylForm M) 0 (rankOne (spinVec a c')) (rankOne (spinVec b c')) =
      (spDot a b) ^ 2 * quarticEval M c' := by
  rw [deriv2_halfWeylForm_spinVec, quarticPolar_diag]

omit [CharZero K] in
/-- Explicit expansion of `ricciForm S U` for symmetric `S` and `U` — avoids nested 4×4 sums. -/
theorem ricciForm_symm_expand {S U : Mat4 K} (hS : S.IsSymm) (hU : U.IsSymm) :
    ricciForm S U =
      2 * (U 0 3 - U 1 2) *
        (S 0 0 * U 0 0 + S 1 1 * U 1 1 + S 2 2 * U 2 2 + S 3 3 * U 3 3
          + 2 * S 0 1 * U 0 1 + 2 * S 0 2 * U 0 2 + 2 * S 0 3 * U 0 3
          + 2 * S 1 2 * U 1 2 + 2 * S 1 3 * U 1 3 + 2 * S 2 3 * U 2 3)
      - (2 * (U 0 0 * (S 0 0 * U 0 3 + S 0 1 * U 1 3 + S 0 2 * U 2 3 + S 0 3 * U 3 3)
            + U 0 1 * (S 0 1 * U 0 3 + S 1 1 * U 1 3 + S 1 2 * U 2 3 + S 1 3 * U 3 3)
            + U 0 2 * (S 0 2 * U 0 3 + S 1 2 * U 1 3 + S 2 2 * U 2 3 + S 2 3 * U 3 3)
            + U 0 3 * (S 0 3 * U 0 3 + S 1 3 * U 1 3 + S 2 3 * U 2 3 + S 3 3 * U 3 3))
        - 2 * (U 0 1 * (S 0 0 * U 0 2 + S 0 1 * U 1 2 + S 0 2 * U 2 2 + S 0 3 * U 2 3)
            + U 1 1 * (S 0 1 * U 0 2 + S 1 1 * U 1 2 + S 1 2 * U 2 2 + S 1 3 * U 2 3)
            + U 1 2 * (S 0 2 * U 0 2 + S 1 2 * U 1 2 + S 2 2 * U 2 2 + S 2 3 * U 2 3)
            + U 1 3 * (S 0 3 * U 0 2 + S 1 3 * U 1 2 + S 2 3 * U 2 2 + S 3 3 * U 2 3))) := by
  have hs10 : S 1 0 = S 0 1 := congrFun (congrFun hS 0) 1
  have hs20 : S 2 0 = S 0 2 := congrFun (congrFun hS 0) 2
  have hs30 : S 3 0 = S 0 3 := congrFun (congrFun hS 0) 3
  have hs21 : S 2 1 = S 1 2 := congrFun (congrFun hS 1) 2
  have hs31 : S 3 1 = S 1 3 := congrFun (congrFun hS 1) 3
  have hs32 : S 3 2 = S 2 3 := congrFun (congrFun hS 2) 3
  have hu10 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
  have hu20 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
  have hu30 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
  have hu21 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
  have hu31 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
  have hu32 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
  have htr : (G0 * U * S * U).trace = (G0 * (U * S * U)).trace := by
    congr 1; simp only [Matrix.mul_assoc]
  rw [ricciForm, G0_trace_mul_symm hU, htr, G0_trace_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]
  simp only [hs10, hs20, hs30, hs21, hs31, hs32, hu10, hu20, hu30, hu21, hu31, hu32]
  ring

/-- **Equation (16):** `R_S(x xᵀ + y yᵀ) = ⟨x,x⟩ S(y,y) + ⟨y,y⟩ S(x,x) - 2 ⟨x,y⟩ S(x,y)`. -/
theorem deriv2_ricciForm_rankOne {S : Mat4 K} (hS : S.IsSymm) (x y : Vec4 K) :
    deriv2 (ricciForm S) 0 (rankOne x) (rankOne y) =
      gDot G0 x x * gDot S y y + gDot G0 y y * gDot S x x - 2 * gDot G0 x y * gDot S x y := by
  have hrx : (rankOne x).IsSymm := by ext i j; simp [rankOne, mul_comm]
  have hry : (rankOne y).IsSymm := by ext i j; simp [rankOne, mul_comm]
  rw [deriv2_zero_of_homog2 (ricciForm_smul S),
    ricciForm_symm_expand hS (hrx.add hry),
    ricciForm_symm_expand hS hrx,
    ricciForm_symm_expand hS hry,
    gDot_G0, gDot_G0, gDot_G0]
  have h01 : S 1 0 = S 0 1 := congrFun (congrFun hS 0) 1
  have h02 : S 2 0 = S 0 2 := congrFun (congrFun hS 0) 2
  have h03 : S 3 0 = S 0 3 := congrFun (congrFun hS 0) 3
  have h12 : S 2 1 = S 1 2 := congrFun (congrFun hS 1) 2
  have h13 : S 3 1 = S 1 3 := congrFun (congrFun hS 1) 3
  have h23 : S 3 2 = S 2 3 := congrFun (congrFun hS 2) 3
  simp only [gDot, rankOne, Matrix.add_apply, Matrix.of_apply, Fin.sum_univ_four]
  simp only [h01, h02, h03, h12, h13, h23]
  ring

theorem deriv2_ricciForm_spinVec {S : Mat4 K} (hS : S.IsSymm) (a a' b b' : Vec2 K) :
    deriv2 (ricciForm S) 0 (rankOne (spinVec a a')) (rankOne (spinVec b b')) =
      -2 * (spDot a b * spDot a' b') * gDot S (spinVec a a') (spinVec b b') := by
  rw [deriv2_ricciForm_rankOne hS, gDot_spinVec_self, gDot_spinVec_self, gDot_spinVec]
  ring

theorem deriv2_ricciForm_alpha {S : Mat4 K} (hS : S.IsSymm) (a b' c' : Vec2 K) :
    deriv2 (ricciForm S) 0 (rankOne (spinVec a b')) (rankOne (spinVec a c')) = 0 := by
  rw [deriv2_ricciForm_spinVec hS, spDot_self]; ring

theorem deriv2_ricciForm_beta {S : Mat4 K} (hS : S.IsSymm) (a b c' : Vec2 K) :
    deriv2 (ricciForm S) 0 (rankOne (spinVec a c')) (rankOne (spinVec b c')) = 0 := by
  rw [deriv2_ricciForm_spinVec hS, spDot_self]; ring

/-- A binary quartic vanishing on all `v ∈ K²` is identically zero. -/
theorem binaryQuartic_eq_zero_of_eval {M : BinaryQuartic K} (hM : ∀ v : Vec2 K, quarticEval M v = 0) :
    M = 0 := by
  have h10 := hM ![1, 0]
  have h01 := hM ![0, 1]
  have h11 := hM ![1, 1]
  have h1m1 := hM ![1, -1]
  have h21 := hM ![2, 1]
  have h2m1 := hM ![2, -1]
  simp only [quarticEval, Matrix.cons_val_zero, Matrix.cons_val_one] at h10 h01 h11 h1m1 h21 h2m1
  have hm0 : M 0 = 0 := by linear_combination h10
  have hm4 : M 4 = 0 := by linear_combination h01
  have hm2 : M 2 = 0 := by
    have h12 : (12 : K) * M 2 = 0 := by linear_combination h11 + h1m1 - 2 * h10 - 2 * h01
    exact (mul_eq_zero.mp h12).resolve_left (by norm_num)
  have hm1 : M 1 = 0 := by
    have h48 : (48 : K) * M 1 = 0 := by linear_combination h21 - h2m1 - 2 * h11 + 2 * h1m1
    exact (mul_eq_zero.mp h48).resolve_left (by norm_num)
  have hm3 : M 3 = 0 := by
    have h8 : (8 : K) * M 3 = 0 := by linear_combination h11 - h1m1 - 8 * hm1
    exact (mul_eq_zero.mp h8).resolve_left (by norm_num)
  ext i; fin_cases i <;> simp [hm0, hm1, hm2, hm3, hm4]

/-- **Lemma 3.4(i) (Directness):** If `W_M + W̃_A + R_S = 0` on symmetric matrices with `S`
symmetric, then `M = 0`, `A = 0`, and `S = 0`. -/
theorem quad_decomp_unique {M A : BinaryQuartic K} {S : Mat4 K} (hS : S.IsSymm)
    (h : ∀ U : Mat4 K, U.IsSymm → halfWeylForm M U + oppHalfWeylForm A U + ricciForm S U = 0) :
    M = 0 ∧ A = 0 ∧ S = 0 := by
  have hder : ∀ X Y : Mat4 K, X.IsSymm → Y.IsSymm →
      deriv2 (halfWeylForm M) 0 X Y + deriv2 (oppHalfWeylForm A) 0 X Y +
        deriv2 (ricciForm S) 0 X Y = 0 := fun X Y hX hY ↦ by
    rw [deriv2_zero_of_homog2 (halfWeylForm_smul M),
      deriv2_zero_of_homog2 (oppHalfWeylForm_smul A),
      deriv2_zero_of_homog2 (ricciForm_smul S)]
    have hXY := h (X + Y) (hX.add hY)
    have hX0 := h X hX
    have hY0 := h Y hY
    linear_combination hXY - hX0 - hY0
  have hrank : ∀ u : Vec4 K, (rankOne u).IsSymm := fun u ↦ by
    ext i j; simp [rankOne, mul_comm]
  have hM : M = 0 := by
    apply binaryQuartic_eq_zero_of_eval
    intro c'
    have h0 := hder (rankOne (spinVec ![1, 0] c')) (rankOne (spinVec ![0, 1] c'))
      (hrank _) (hrank _)
    rw [deriv2_halfWeylForm_beta, deriv2_oppHalfWeylForm_beta, deriv2_ricciForm_beta hS] at h0
    have hsp : spDot (![1, 0] : Vec2 K) ![0, 1] = 1 := by simp [spDot]
    rw [hsp] at h0
    linear_combination h0
  have hA : A = 0 := by
    apply binaryQuartic_eq_zero_of_eval
    intro a
    have h0 := hder (rankOne (spinVec a ![1, 0])) (rankOne (spinVec a ![0, 1]))
      (hrank _) (hrank _)
    rw [deriv2_halfWeylForm_alpha, deriv2_oppHalfWeylForm_alpha, deriv2_ricciForm_alpha hS] at h0
    have hsp : spDot (![1, 0] : Vec2 K) ![0, 1] = 1 := by simp [spDot]
    rw [hsp] at h0
    linear_combination h0
  subst hM; subst hA
  have hR : ∀ a a' b b' : Vec2 K,
      spDot a b * spDot a' b' * gDot S (spinVec a a') (spinVec b b') = 0 := by
    intro a a' b b'
    have h0 := hder (rankOne (spinVec a a')) (rankOne (spinVec b b')) (hrank _) (hrank _)
    have hw0 : deriv2 (halfWeylForm (0 : BinaryQuartic K)) 0
        (rankOne (spinVec a a')) (rankOne (spinVec b b')) = 0 := by
      rw [deriv2_halfWeylForm_spinVec, quarticPolar_expand]; simp
    have hwt0 : deriv2 (oppHalfWeylForm (0 : BinaryQuartic K)) 0
        (rankOne (spinVec a a')) (rankOne (spinVec b b')) = 0 := by
      rw [deriv2_zero_of_homog2 (oppHalfWeylForm_smul 0)]; simp [oppHalfWeylForm_expand]
    rw [hw0, hwt0, deriv2_ricciForm_spinVec hS] at h0
    have h2 : (2 : K) * (spDot a b * spDot a' b' * gDot S (spinVec a a') (spinVec b b')) = 0 := by
      linear_combination -h0
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hSnull : ∀ a a' b b' : Vec2 K, spDot a b ≠ 0 → spDot a' b' ≠ 0 →
      gDot S (spinVec a a') (spinVec b b') = 0 := fun a a' b b' hab hab' ↦
    (mul_eq_zero.mp (hR a a' b b')).resolve_left (mul_ne_zero hab hab')
  have e03 := hSnull ![1, 0] ![1, 0] ![0, 1] ![0, 1] (by simp [spDot]) (by simp [spDot])
  have e12 := hSnull ![1, 0] ![0, 1] ![0, 1] ![1, 0] (by simp [spDot]) (by simp [spDot])
  have e00 := hSnull ![1, 0] ![1, 0] ![1, 1] ![1, 1] (by simp [spDot]) (by simp [spDot])
  have e00m := hSnull ![1, 0] ![1, 0] ![1, -1] ![1, 1] (by simp [spDot]) (by simp [spDot])
  have e00m2 := hSnull ![1, 0] ![1, 0] ![1, 1] ![1, -1] (by simp [spDot]) (by simp [spDot])
  have e33 := hSnull ![0, 1] ![0, 1] ![1, 1] ![1, 1] (by simp [spDot]) (by simp [spDot])
  have e33m := hSnull ![0, 1] ![0, 1] ![1, -1] ![1, 1] (by simp [spDot]) (by simp [spDot])
  have e33m2 := hSnull ![0, 1] ![0, 1] ![1, 1] ![1, -1] (by simp [spDot]) (by simp [spDot])
  have e11 := hSnull ![1, 0] ![0, 1] ![1, 1] ![1, 1] (by simp [spDot]) (by simp [spDot])
  have e22 := hSnull ![0, 1] ![1, 0] ![1, 1] ![1, 1] (by simp [spDot]) (by simp [spDot])
  have h10 : S 1 0 = S 0 1 := congrFun (congrFun hS 0) 1
  have h20 : S 2 0 = S 0 2 := congrFun (congrFun hS 0) 2
  have h30 : S 3 0 = S 0 3 := congrFun (congrFun hS 0) 3
  have h21 : S 2 1 = S 1 2 := congrFun (congrFun hS 1) 2
  have h31 : S 3 1 = S 1 3 := congrFun (congrFun hS 1) 3
  have h32 : S 3 2 = S 2 3 := congrFun (congrFun hS 2) 3
  simp only [gDot, Fin.sum_univ_four, spinVec_0, spinVec_1, spinVec_2, spinVec_3,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    h10, h20, h30, h21, h31, h32] at e03 e12 e00 e00m e00m2 e33 e33m e33m2 e11 e22
  have s03 : S 0 3 = 0 := by linear_combination e03
  have s12 : S 1 2 = 0 := by linear_combination e12
  have s00 : S 0 0 = 0 := by
    have h2 : (2 : K) * S 0 0 = 0 := by linear_combination e00m + e00m2 + 2 * e03
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have s01 : S 0 1 = 0 := by
    have h2 : (2 : K) * S 0 1 = 0 := by linear_combination e00 - e00m2 - 2 * e03
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have s02 : S 0 2 = 0 := by
    have h2 : (2 : K) * S 0 2 = 0 := by linear_combination e00 - e00m - 2 * e03
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have s33 : S 3 3 = 0 := by
    have h2 : (2 : K) * S 3 3 = 0 := by linear_combination 2 * e03 - e33m - e33m2
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have s13 : S 1 3 = 0 := by
    have h2 : (2 : K) * S 1 3 = 0 := by linear_combination e33 + e33m - 2 * e03
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have s23 : S 2 3 = 0 := by
    have h2 : (2 : K) * S 2 3 = 0 := by linear_combination e33 + e33m2 - 2 * e03
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have s11 : S 1 1 = 0 := by linear_combination e11 - s01 - s12 - s13
  have s22 : S 2 2 = 0 := by linear_combination e22 - s02 - s12 - s23
  refine ⟨rfl, rfl, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h10, h20, h30, h21, h31, h32, s00, s01, s02, s03, s11, s12, s13, s22, s23, s33]

/-- Helper: `2 × 2` minor `U_{a,b; c,d} = U a c * U b d - U a d * U b c`. -/
def minor2 (U : Mat4 K) (a b c d : Fin 4) : K :=
  U a c * U b d - U a d * U b c

private def pairIdx : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

private theorem pairIdx_surj (i j : Fin 4) (h : i < j) : ∃ p : Fin 6, pairIdx p = (i, j) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd h (by decide)
    | exact ⟨0, rfl⟩
    | exact ⟨1, rfl⟩
    | exact ⟨2, rfl⟩
    | exact ⟨3, rfl⟩
    | exact ⟨4, rfl⟩
    | exact ⟨5, rfl⟩

omit [CharZero K] in
theorem symBasis_isSymm (i j : Fin 4) : (symBasis (K := K) i j).IsSymm := by
  simp [Matrix.IsSymm, symBasis, Matrix.transpose_single, add_comm]

private theorem minor2_decomp_pair (p q : Fin 6) (hpq : p ≤ q) :
    ∃ (M A : BinaryQuartic K) (S : Mat4 K), S.IsSymm ∧
      ∀ U : Mat4 K, U.IsSymm →
        minor2 U (pairIdx p).1 (pairIdx p).2 (pairIdx q).1 (pairIdx q).2 =
          halfWeylForm M U + oppHalfWeylForm A U + ricciForm S U := by
  fin_cases p <;> fin_cases q <;> try exact absurd hpq (by decide)
  · refine ⟨0, ![1, 0, 0, 0, 0], 0, isSymm_zero, fun U hU ↦ ?_⟩
    have h10 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
    rw [ricciForm_symm_expand isSymm_zero hU, oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, h10]
  · refine ⟨0, 0, (-1 / 2 : K) • symBasis 0 0, (symBasis_isSymm 0 0).smul _, fun U hU ↦ ?_⟩
    have h10 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
    rw [ricciForm_symm_expand ((symBasis_isSymm 0 0).smul _) hU, oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, symBasis, h10]; ring
  · refine ⟨0, ![0, 1 / 4, 0, 0, 0], (-1 / 2 : K) • symBasis 0 1,
      (symBasis_isSymm 0 1).smul _, fun U hU ↦ ?_⟩
    have h10 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
    have h21 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    rw [ricciForm_symm_expand ((symBasis_isSymm 0 1).smul _) hU, oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, symBasis, h10, h21]; ring
  · refine ⟨0, ![0, -1 / 4, 0, 0, 0], (-1 / 2 : K) • symBasis 0 1,
      (symBasis_isSymm 0 1).smul _, fun U hU ↦ ?_⟩
    have h21 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    rw [ricciForm_symm_expand ((symBasis_isSymm 0 1).smul _) hU, oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, symBasis, h21]; ring
  · refine ⟨0, 0, (-1 / 2 : K) • symBasis 1 1, (symBasis_isSymm 1 1).smul _, fun U hU ↦ ?_⟩
    rw [ricciForm_symm_expand ((symBasis_isSymm 1 1).smul _) hU, oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, symBasis]; ring
  · refine ⟨0, ![0, 0, 1 / 6, 0, 0], (1 / 6 : K) • symBasis 0 3 + (-1 / 6 : K) • symBasis 1 2,
      ((symBasis_isSymm 0 3).smul _).add ((symBasis_isSymm 1 2).smul _), fun U hU ↦ ?_⟩
    have h21 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    rw [ricciForm_symm_expand (((symBasis_isSymm 0 3).smul _).add ((symBasis_isSymm 1 2).smul _)) hU,
      oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, symBasis, h21]; ring
  · refine ⟨![1, 0, 0, 0, 0], 0, 0, isSymm_zero, fun U hU ↦ ?_⟩
    have h20 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
    rw [ricciForm_symm_expand isSymm_zero hU, oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, h20]
  · refine ⟨![0, 1 / 4, 0, 0, 0], 0, (-1 / 2 : K) • symBasis 0 2,
      (symBasis_isSymm 0 2).smul _, fun U hU ↦ ?_⟩
    have h20 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
    rw [ricciForm_symm_expand ((symBasis_isSymm 0 2).smul _) hU, oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, symBasis, h20]; ring
  · refine ⟨![0, 1 / 4, 0, 0, 0], 0, (1 / 2 : K) • symBasis 0 2,
      (symBasis_isSymm 0 2).smul _, fun U hU ↦ ?_⟩
    have h21 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    rw [ricciForm_symm_expand ((symBasis_isSymm 0 2).smul _) hU, oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, symBasis, h21]; ring
  · refine ⟨![0, 0, 1 / 6, 0, 0], 0, (1 / 6 : K) • symBasis 0 3 + (-1 / 6 : K) • symBasis 1 2,
      ((symBasis_isSymm 0 3).smul _).add ((symBasis_isSymm 1 2).smul _), fun U hU ↦ ?_⟩
    have h21 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    rw [ricciForm_symm_expand (((symBasis_isSymm 0 3).smul _).add ((symBasis_isSymm 1 2).smul _)) hU,
      oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, symBasis, h21]; ring
  · refine ⟨0, 0, (-1 / 2 : K) • symBasis 2 2, (symBasis_isSymm 2 2).smul _, fun U hU ↦ ?_⟩
    rw [ricciForm_symm_expand ((symBasis_isSymm 2 2).smul _) hU, oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, symBasis]; ring
  · refine ⟨![0, 0, 1 / 6, 0, 0], ![0, 0, 1 / 6, 0, 0],
      (-2 / 3 : K) • symBasis 0 3 + (-1 / 3 : K) • symBasis 1 2,
      ((symBasis_isSymm 0 3).smul _).add ((symBasis_isSymm 1 2).smul _), fun U hU ↦ ?_⟩
    have h21 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    have h30 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
    rw [ricciForm_symm_expand (((symBasis_isSymm 0 3).smul _).add ((symBasis_isSymm 1 2).smul _)) hU,
      oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, symBasis, h21, h30]; ring
  · refine ⟨![0, 0, 1 / 6, 0, 0], ![0, 0, -1 / 6, 0, 0], 0, isSymm_zero, fun U hU ↦ ?_⟩
    have h21 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    have h31 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
    have h32 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
    rw [ricciForm_symm_expand isSymm_zero hU, oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, h21, h31, h32]; ring
  · refine ⟨![0, 0, 0, 1 / 4, 0], 0, (-1 / 2 : K) • symBasis 1 3,
      (symBasis_isSymm 1 3).smul _, fun U hU ↦ ?_⟩
    have h31 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
    rw [ricciForm_symm_expand ((symBasis_isSymm 1 3).smul _) hU, oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, symBasis, h31]; ring
  · refine ⟨0, ![0, 0, 0, 1 / 4, 0], (-1 / 2 : K) • symBasis 2 3,
      (symBasis_isSymm 2 3).smul _, fun U hU ↦ ?_⟩
    have h21 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    have h32 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
    rw [ricciForm_symm_expand ((symBasis_isSymm 2 3).smul _) hU, oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, symBasis, h21, h32]; ring
  · refine ⟨![0, 0, 1 / 6, 0, 0], ![0, 0, 1 / 6, 0, 0],
      (1 / 3 : K) • symBasis 0 3 + (2 / 3 : K) • symBasis 1 2,
      ((symBasis_isSymm 0 3).smul _).add ((symBasis_isSymm 1 2).smul _), fun U hU ↦ ?_⟩
    have h21 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    rw [ricciForm_symm_expand (((symBasis_isSymm 0 3).smul _).add ((symBasis_isSymm 1 2).smul _)) hU,
      oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, symBasis, h21]; ring
  · refine ⟨![0, 0, 0, 1 / 4, 0], 0, (1 / 2 : K) • symBasis 1 3,
      (symBasis_isSymm 1 3).smul _, fun U hU ↦ ?_⟩
    have h21 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    rw [ricciForm_symm_expand ((symBasis_isSymm 1 3).smul _) hU, oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, symBasis, h21]; ring
  · refine ⟨0, ![0, 0, 0, -1 / 4, 0], (-1 / 2 : K) • symBasis 2 3,
      (symBasis_isSymm 2 3).smul _, fun U hU ↦ ?_⟩
    have h21 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    rw [ricciForm_symm_expand ((symBasis_isSymm 2 3).smul _) hU, oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, symBasis, h21]; ring
  · refine ⟨![0, 0, 0, 0, 1], 0, 0, isSymm_zero, fun U hU ↦ ?_⟩
    have h31 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
    rw [ricciForm_symm_expand isSymm_zero hU, oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, h31]
  · refine ⟨0, 0, (-1 / 2 : K) • symBasis 3 3, (symBasis_isSymm 3 3).smul _, fun U hU ↦ ?_⟩
    have h32 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
    rw [ricciForm_symm_expand ((symBasis_isSymm 3 3).smul _) hU, oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, symBasis, h32]; ring
  · refine ⟨0, ![0, 0, 0, 0, 1], 0, isSymm_zero, fun U hU ↦ ?_⟩
    have h32 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
    rw [ricciForm_symm_expand isSymm_zero hU, oppHalfWeylForm_expand]
    simp [pairIdx, minor2, halfWeylForm, h32]

/-- **Lemma 3.4(i) (Spanning):** Every `2 × 2` minor of a symmetric `4 × 4` matrix `U`
lies in `{W_M} + {W̃_A} + {R_S}`. -/
theorem minor2_decomp (a b c d : Fin 4) :
    ∃ (M A : BinaryQuartic K) (S : Mat4 K), S.IsSymm ∧
      ∀ U : Mat4 K, U.IsSymm →
        minor2 U a b c d = halfWeylForm M U + oppHalfWeylForm A U + ricciForm S U := by
  have hzero : ∃ (M A : BinaryQuartic K) (S : Mat4 K), S.IsSymm ∧
      ∀ U : Mat4 K, U.IsSymm → (0 : K) = halfWeylForm M U + oppHalfWeylForm A U + ricciForm S U :=
    ⟨0, 0, 0, isSymm_zero, fun U _ ↦ by simp [halfWeylForm, oppHalfWeylForm, ricciForm]⟩
  have hneg : ∀ {f : Mat4 K → K},
      (∃ (M A : BinaryQuartic K) (S : Mat4 K), S.IsSymm ∧
        ∀ U : Mat4 K, U.IsSymm → f U = halfWeylForm M U + oppHalfWeylForm A U + ricciForm S U) →
      ∃ (M A : BinaryQuartic K) (S : Mat4 K), S.IsSymm ∧
        ∀ U : Mat4 K, U.IsSymm → -f U = halfWeylForm M U + oppHalfWeylForm A U + ricciForm S U := by
    rintro f ⟨M, A, S, hS, hf⟩
    refine ⟨-M, -A, -S, hS.neg, fun U hU ↦ ?_⟩
    rw [hf U hU]
    simp only [halfWeylForm, oppHalfWeylForm, ricciForm, Pi.neg_apply, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.trace_neg]
    ring
  have hsym : ∀ x y z w : Fin 4, ∀ U : Mat4 K, U.IsSymm → minor2 U x y z w = minor2 U z w x y := by
    intro x y z w U hU
    have h1 : U z x = U x z := congrFun (congrFun hU x) z
    have h2 : U w y = U y w := congrFun (congrFun hU y) w
    have h3 : U z y = U y z := congrFun (congrFun hU y) z
    have h4 : U w x = U x w := congrFun (congrFun hU x) w
    simp only [minor2, h1, h2, h3, h4]; ring
  have hlt_lt : ∀ x y z w : Fin 4, x < y → z < w →
      ∃ (M A : BinaryQuartic K) (S : Mat4 K), S.IsSymm ∧
        ∀ U : Mat4 K, U.IsSymm →
          minor2 U x y z w = halfWeylForm M U + oppHalfWeylForm A U + ricciForm S U := by
    intro x y z w hxy hzw
    obtain ⟨p, hp⟩ := pairIdx_surj x y hxy
    obtain ⟨q, hq⟩ := pairIdx_surj z w hzw
    rcases le_total p q with hpq | hqp
    · obtain ⟨M, A, S, hS, h⟩ := minor2_decomp_pair (K := K) p q hpq
      refine ⟨M, A, S, hS, fun U hU ↦ ?_⟩
      have := h U hU; rwa [hp, hq] at this
    · obtain ⟨M, A, S, hS, h⟩ := minor2_decomp_pair (K := K) q p hqp
      refine ⟨M, A, S, hS, fun U hU ↦ ?_⟩
      rw [hsym x y z w U hU]
      have := h U hU; rwa [hp, hq] at this
  have hswap1 : ∀ x y z w : Fin 4, ∀ U : Mat4 K, minor2 U y x z w = -minor2 U x y z w := by
    intros; simp only [minor2]; ring
  have hswap2 : ∀ x y z w : Fin 4, ∀ U : Mat4 K, minor2 U x y w z = -minor2 U x y z w := by
    intros; simp only [minor2]; ring
  rcases lt_trichotomy a b with hab | rfl | hba
  · rcases lt_trichotomy c d with hcd | rfl | hdc
    · exact hlt_lt a b c d hab hcd
    · obtain ⟨M, A, S, hS, h⟩ := hzero
      exact ⟨M, A, S, hS, fun U hU ↦ by rw [minor2, mul_comm (U a c), sub_self]; exact h U hU⟩
    · obtain ⟨M, A, S, hS, h⟩ := hneg (hlt_lt a b d c hab hdc)
      exact ⟨M, A, S, hS, fun U hU ↦ by rw [hswap2 a b d c, h U hU]⟩
  · obtain ⟨M, A, S, hS, h⟩ := hzero
    exact ⟨M, A, S, hS, fun U hU ↦ by rw [minor2, mul_comm (U a c), sub_self]; exact h U hU⟩
  · rcases lt_trichotomy c d with hcd | rfl | hdc
    · obtain ⟨M, A, S, hS, h⟩ := hneg (hlt_lt b a c d hba hcd)
      exact ⟨M, A, S, hS, fun U hU ↦ by rw [hswap1 b a c d, h U hU]⟩
    · obtain ⟨M, A, S, hS, h⟩ := hzero
      exact ⟨M, A, S, hS, fun U hU ↦ by rw [minor2, sub_self]; exact h U hU⟩
    · obtain ⟨M, A, S, hS, h⟩ := hlt_lt b a d c hba hdc
      exact ⟨M, A, S, hS, fun U hU ↦ by rw [hswap1, hswap2, neg_neg]; exact h U hU⟩

/-- **Lemma 3.2(ii) (cubic case):** `deriv3 e3G0 0 (x xᵀ) (y yᵀ) (z zᵀ) = 2 ⟨x,y⟩ ⟨x,z⟩ ⟨y,z⟩`
on `G₀`-null triples. -/
theorem deriv3_e3G0_spinVec (a a' b b' c c' : Vec2 K) :
    deriv3 (e3G0 (K := K)) 0
      (rankOne (spinVec a a')) (rankOne (spinVec b b')) (rankOne (spinVec c c')) =
      2 * gDot G0 (spinVec a a') (spinVec b b') *
        gDot G0 (spinVec a a') (spinVec c c') *
        gDot G0 (spinVec b b') (spinVec c c') := by
  rw [deriv3_zero_of_homog3 (trace_adjugate_smul G0)]
  simp only [e3G0_expand, rankOne, gDot_spinVec, spDot, Matrix.add_apply, Matrix.of_apply,
    spinVec_0, spinVec_1, spinVec_2, spinVec_3]
  ring

/-- **Lemma 5.1 (Quadratic identity `★` for binary quartics):** Equation (17). -/
theorem binaryQuartic_star_identity (M : BinaryQuartic K) (a' b' c' : Vec2 K) :
    -(1 / 2 : K) * spDot a' b' * (quarticPolar M a' a' b' b' * quarticPolar M c' c' c' c'
        + quarticPolar M a' a' c' c' * quarticPolar M b' b' c' c')
      - spDot b' c' * quarticPolar M a' a' c' c' * quarticPolar M a' b' b' c'
      + spDot a' c' * quarticPolar M b' b' c' c' * quarticPolar M a' a' b' c'
      = -(1 / 2 : K) * invI M * spDot a' b' * (spDot a' c') ^ 2 * (spDot b' c') ^ 2 := by
  simp only [spDot, quarticPolar_expand, invI]
  ring

end MinorForms

/-! ## Universal normal form on graphs and Plücker form machinery -/

section PluckerMachinery

variable {K : Type*} [Field K] [CharZero K]

/-- On a symmetric matrix `U`, `universalForm M (graphFrame U) = universalAffine M U`. -/
theorem universalForm_graphFrame (M : BinaryQuartic K) {U : Mat4 K} (hU : U.IsSymm) :
    universalForm M (graphFrame U) = universalAffine M U := by
  have h10 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
  have h20 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
  have h30 : U 3 0 = U 0 3 := congrFun (congrFun hU 0) 3
  have h21 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
  have h31 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
  have h32 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
  simp only [universalForm, universalAffine, frameMinor, graphFrame, rowIdx,
    halfWeylForm, e3G0_expand, G0_trace_mul, det_fin_four, Matrix.submatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  norm_num [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.one_apply]
  simp only [h10, h20, h30, h21, h31, h32]
  ring

omit [CharZero K] in
theorem isPluckerForm_universalForm (M : BinaryQuartic K) :
    IsPluckerForm (universalForm M) := by
  refine ⟨[(2, ![0, 1, 2, 4]), (-2, ![0, 1, 5, 3]), (M 0, ![4, 1, 6, 3]),
      (2 * M 1, ![4, 1, 2, 6]), (2 * M 1, ![0, 4, 6, 3]),
      (M 2, ![4, 1, 2, 7]), (M 2, ![0, 5, 6, 3]), (2 * M 2, ![0, 4, 7, 3]),
      (2 * M 2, ![0, 4, 2, 6]), (2 * M 3, ![0, 4, 2, 7]), (2 * M 3, ![0, 5, 2, 6]),
      (M 4, ![0, 5, 2, 7]), (-(invI M / 2), ![3, 5, 6, 7]),
      (-(invI M / 2), ![2, 4, 6, 7]), (-invJ M, ![4, 5, 6, 7])], fun L ↦ ?_⟩
  simp only [universalForm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

omit [CharZero K] in
/-- Right multiplication of a frame `L` by `A : Mat4 K` scales every Plücker form by `A.det`. -/
theorem IsPluckerForm.mul_right {F : Frame4 K → K} (hF : IsPluckerForm F)
    (L : Frame4 K) (A : Mat4 K) : F (L * A) = A.det * F L := by
  rcases hF with ⟨terms, hterms⟩
  rw [hterms (L * A), hterms L]
  clear hterms F
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, ih]
    congr 1
    have hsub : (L * A).submatrix (fun i ↦ rowIdx (t.2 i)) id =
        (L.submatrix (fun i ↦ rowIdx (t.2 i)) id) * A := by
      ext i j; simp [Matrix.mul_apply]
    simp only [frameMinor, hsub, Matrix.det_mul]; ring

omit [CharZero K] in
/-- Expanding `det(g_{r, :} * L)` expresses `frameMinor r (g * L)` as a linear combination of
`frameMinor s L` over all `s : Fin 4 → Fin 8`. -/
theorem frameMinor_mul_left (r : Fin 4 → Fin 8)
    (g : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) K) :
    ∃ terms : List (K × (Fin 4 → Fin 8)),
      ∀ L : Frame4 K, frameMinor r (g * L) = (terms.map fun t ↦ t.1 * frameMinor t.2 L).sum := by
  let coeff (s : Fin 4 → Fin 8) : K := ∏ i : Fin 4, g (rowIdx (r i)) (rowIdx (s i))
  let allS : List (Fin 4 → Fin 8) := (Finset.univ : Finset (Fin 4 → Fin 8)).toList
  refine ⟨allS.map fun s ↦ (coeff s, s), fun L ↦ ?_⟩
  have hsum : (List.map (fun t : K × (Fin 4 → Fin 8) ↦ t.1 * frameMinor t.2 L)
      (allS.map fun s ↦ (coeff s, s))).sum =
      ∑ s : Fin 4 → Fin 8, coeff s * frameMinor s L := by
    rw [List.map_map]
    change (List.map (fun s ↦ coeff s * frameMinor s L) Finset.univ.toList).sum = _
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hsum]
  have hrowIdx : Function.Bijective rowIdx := by
    constructor
    · intro a b h
      fin_cases a <;> fin_cases b <;> simp [rowIdx] at h ⊢
    · rintro (a | a)
      · exact ⟨⟨a.val, by omega⟩, by simp [rowIdx, a.isLt]⟩
      · exact ⟨⟨a.val + 4, by omega⟩, by simp [rowIdx]⟩
  let e : Fin 8 ≃ Fin 4 ⊕ Fin 4 := Equiv.ofBijective rowIdx hrowIdx
  have hmul : ∀ i j, ((g * L).submatrix (fun i ↦ rowIdx (r i)) id) i j =
      ∑ k : Fin 8, g (rowIdx (r i)) (rowIdx k) * L (rowIdx k) j := fun i j ↦ by
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
    exact (Equiv.sum_comp e (fun x ↦ g (rowIdx (r i)) x * L x j)).symm
  have hdet_row : ∀ M : Mat4 K, M.det = ∑ σ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ : K) * ∏ i : Fin 4, M i (σ i) := fun M ↦ by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Matrix.transpose_apply]
  simp only [frameMinor]
  rw [hdet_row]
  conv_lhs =>
    arg 2; ext σ; arg 2; arg 2; ext i; rw [hmul i (σ i)]
  conv_lhs =>
    arg 2; ext σ; rw [Fintype.prod_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hdet_row, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [coeff, Matrix.submatrix_apply, id_eq, Finset.prod_mul_distrib]
  ring

omit [CharZero K] in
/-- **Lemma 2.1(ii):** `Sp(8, K)` preserves the space of Plücker forms. -/
theorem IsPluckerForm.pullback {F : Frame4 K → K} (hF : IsPluckerForm F)
    (g : symplecticGroup (Fin 4) K) : IsPluckerForm (spPullback g F) := by
  rcases hF with ⟨terms, hterms⟩
  induction terms generalizing F with
  | nil =>
    refine ⟨[], fun L ↦ ?_⟩
    simp only [spPullback, hterms, List.map_nil, List.sum_nil]
  | cons t ts ih =>
    obtain ⟨ts', hts'⟩ := frameMinor_mul_left t.2 g.val
    obtain ⟨rest, hrest⟩ := ih (F := fun L ↦ (ts.map fun u ↦ u.1 * frameMinor u.2 L).sum)
      (fun _ ↦ rfl)
    refine ⟨(ts'.map fun u ↦ (t.1 * u.1, u.2)) ++ rest, fun L ↦ ?_⟩
    rw [spPullback, hterms (g.val * L), List.map_cons, List.sum_cons, List.map_append,
      List.sum_append]
    have hrestL := hrest L
    rw [spPullback] at hrestL
    rw [← hrestL, hts' L]
    congr 1
    clear hts' hrestL hrest ih hterms F rest ts
    induction ts' with
    | nil => simp
    | cons u us ihu => simp only [List.map_cons, List.sum_cons, mul_add, mul_assoc, ihu]

end PluckerMachinery

end Sma4D
