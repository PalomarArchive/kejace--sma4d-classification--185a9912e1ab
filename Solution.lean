module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.SymplecticGroup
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

open Matrix
open scoped BigOperators

abbrev Mat4 (K : Type*) := Matrix (Fin 4) (Fin 4) K
abbrev Mat2 (K : Type*) := Matrix (Fin 2) (Fin 2) K
abbrev Vec4 (K : Type*) := Fin 4 → K
abbrev Vec2 (K : Type*) := Fin 2 → K
abbrev Frame4 (K : Type*) := Matrix (Fin 4 ⊕ Fin 4) (Fin 4) K
abbrev BinaryQuartic (K : Type*) := Fin 5 → K

/-! ## Spinors, binary quartics, and Petrov types -/

/-- The standard `2 × 2` symplectic form `ε = [[0, 1], [-1, 0]]`. -/
def eps2 {K : Type*} [Ring K] : Mat2 K := !![0, 1; -1, 0]

/-- Standard split symbol `G₀ = antidiag(1, -1, -1, 1)`, with `tr(G₀ U) = 2(u₁₄ - u₂₃)`. -/
def G0 {K : Type*} [Ring K] : Mat4 K :=
  !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, 0]

/-- Bilinear pairing `⟨u, v⟩_G = uᵀ G v`. -/
def gDot {K : Type*} [CommRing K] (G : Mat4 K) (u v : Vec4 K) : K :=
  ∑ i, ∑ j, u i * G i j * v j

/-- Rank-one symmetric matrix `u uᵀ`. -/
def rankOne {K : Type*} [Mul K] (u : Vec4 K) : Mat4 K :=
  Matrix.of fun i j ↦ u i * u j

/-- Symmetric outer product `u ⊙ v = (u vᵀ + v uᵀ) / 2`. -/
def symOuter {K : Type*} [Field K] (u v : Vec4 K) : Mat4 K :=
  Matrix.of fun i j ↦ (1 / 2 : K) * (u i * v j + v i * u j)

/-- Polarisation `M(p, q, r, s)` of a binary quartic `M`. -/
def quarticPolar {K : Type*} [CommRing K] (M : BinaryQuartic K) (p q r s : Vec2 K) : K :=
  ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
    M ⟨a.val + b.val + c.val + d.val, by omega⟩ * p a * q b * r c * s d

/-- Classical invariant `I(M) = m₀ m₄ - 4 m₁ m₃ + 3 m₂²`. -/
def invI {K : Type*} [CommRing K] (M : BinaryQuartic K) : K :=
  M 0 * M 4 - 4 * M 1 * M 3 + 3 * M 2 ^ 2

/-- Classical invariant `J(M) = det [[m₀, m₁, m₂], [m₁, m₂, m₃], [m₂, m₃, m₄]]`. -/
def invJ {K : Type*} [CommRing K] (M : BinaryQuartic K) : K :=
  M 0 * M 2 * M 4 + 2 * M 1 * M 2 * M 3 - M 2 ^ 3 - M 0 * M 3 ^ 2 - M 1 ^ 2 * M 4

/-- Right composition `(M ∘ B)` on binary quartics. -/
def quarticComp {K : Type*} [CommRing K] (B : Mat2 K) (M : BinaryQuartic K) : BinaryQuartic K :=
  let e0 : Vec2 K := ![B 0 0, B 1 0]
  let e1 : Vec2 K := ![B 0 1, B 1 1]
  ![quarticPolar M e0 e0 e0 e0,
    quarticPolar M e0 e0 e0 e1,
    quarticPolar M e0 e0 e1 e1,
    quarticPolar M e0 e1 e1 e1,
    quarticPolar M e1 e1 e1 e1]

/-- Equivalence of binary quartics under `GL₂(K)`. -/
def GL2Equiv {K : Type*} [CommRing K] (M₁ M₂ : BinaryQuartic K) : Prop :=
  ∃ B : Mat2 K, IsUnit B.det ∧ quarticComp B M₁ = M₂

/-- Infinitesimal `gl(2, K)` action on binary quartics. -/
def gl2InfAct {K : Type*} [CommRing K] (X : Mat2 K) (M : BinaryQuartic K) : BinaryQuartic K :=
  ![4 * X 0 0 * M 0 + 4 * X 1 0 * M 1,
    X 0 1 * M 0 + (3 * X 0 0 + X 1 1) * M 1 + 3 * X 1 0 * M 2,
    2 * X 0 1 * M 1 + (2 * X 0 0 + 2 * X 1 1) * M 2 + 2 * X 1 0 * M 3,
    3 * X 0 1 * M 2 + (X 0 0 + 3 * X 1 1) * M 3 + X 1 0 * M 4,
    4 * X 0 1 * M 3 + 4 * X 1 1 * M 4]

/-- The `K`-linear map `X ↦ gl2InfAct X M` from `Mat2 K` to `BinaryQuartic K`. -/
def gl2InfActLM {K : Type*} [CommRing K] (M : BinaryQuartic K) :
    Mat2 K →ₗ[K] BinaryQuartic K where
  toFun X := gl2InfAct X M
  map_add' X Y := by ext i; fin_cases i <;> simp [gl2InfAct] <;> ring
  map_smul' c X := by ext i; fin_cases i <;> simp [gl2InfAct] <;> ring

/-- The Lie-algebra stabilizer `stab_{gl(2, K)}(M)` of a binary quartic `M`. -/
def lieStabGL2 {K : Type*} [CommRing K] (M : BinaryQuartic K) : Submodule K (Mat2 K) :=
  LinearMap.ker (gl2InfActLM M)

/-- The six Petrov types of binary quartics. -/
inductive PetrovType
  | O
  | N
  | III
  | D
  | II
  | I
  deriving DecidableEq, Repr

/-- Canonical representative binary quartics for all six Petrov types. -/
def repQuartic {K : Type*} [Ring K] : PetrovType → K → BinaryQuartic K
  | .O, _ => ![0, 0, 0, 0, 0]
  | .N, _ => ![1, 0, 0, 0, 0]
  | .III, _ => ![0, 1, 0, 0, 0]
  | .D, _ => ![0, 0, 1, 0, 0]
  | .II, _ => ![1, 0, 1, 0, 0]
  | .I, μ => ![1, 0, μ, 0, 1]

/-- Projective `S₃`-permutation equivalence of general heavenly parameter triples `(α, β, -(α + β))`. -/
def ParamPermEquiv {R : Type*} [CommRing R] (α₁ β₁ α₂ β₂ : R) : Prop :=
  let t₁ : Fin 3 → R := ![α₁, β₁, -(α₁ + β₁)]
  let t₂ : Fin 3 → R := ![α₂, β₂, -(α₂ + β₂)]
  ∃ c : R, c ≠ 0 ∧ ∃ σ : Equiv.Perm (Fin 3), ∀ i : Fin 3, t₁ i = c * t₂ (σ i)

/-! ## Lagrangian Grassmannian `LG(4, 8)`, Plücker forms, and the six DF equations -/

/-- A full-rank isotropic `8 × 4` Lagrangian frame in `K⁸`. -/
def IsLagrangian {K : Type*} [CommRing K] (L : Frame4 K) : Prop :=
  Function.Injective L.mulVec ∧ L.transpose * Matrix.J (Fin 4) K * L = 0

/-- Graph chart embedding `U ↦ (I₄ ; U)ᵀ` of symmetric `4 × 4` matrices into `LG(4, 8)`. -/
def graphFrame {K : Type*} [Ring K] (U : Mat4 K) : Frame4 K :=
  Matrix.fromRows 1 U

/-- Helper indexing `Fin 8` into `Fin 4 ⊕ Fin 4`. -/
def rowIdx (k : Fin 8) : Fin 4 ⊕ Fin 4 :=
  if h : k.val < 4 then Sum.inl ⟨k.val, h⟩ else Sum.inr ⟨k.val - 4, by omega⟩

/-- The `4 × 4` minor of an `8 × 4` frame `L` on rows `(r₀, r₁, r₂, r₃) ∈ (Fin 8)⁴`. -/
def frameMinor {K : Type*} [CommRing K] (r : Fin 4 → Fin 8) (L : Frame4 K) : K :=
  (L.submatrix (fun i ↦ rowIdx (r i)) id).det

/-- A function `F : Frame4 K → K` is a Plücker form (`F ∈ Λ⁴(K⁸)*`). -/
def IsPluckerForm {K : Type*} [CommRing K] (F : Frame4 K → K) : Prop :=
  ∃ terms : List (K × (Fin 4 → Fin 8)),
    ∀ L : Frame4 K, F L = (terms.map fun t ↦ t.1 * frameMinor t.2 L).sum

/-- Pullback `(g* F)(L) = F(g L)` of a Plücker form by `g ∈ Sp(8, K)`. -/
def spPullback {K : Type*} [CommRing K] (g : symplecticGroup (Fin 4) K)
    (F : Frame4 K → K) : Frame4 K → K :=
  fun L ↦ F (g.val * L)

/-- Two Plücker forms define `Sp(8, K)`-equivalent hyperplane sections of `LG(4, 8)`. -/
def SpEquiv {K : Type*} [Field K] (F₁ F₂ : Frame4 K → K) : Prop :=
  ∃ g : symplecticGroup (Fin 4) K, ∃ c : K, c ≠ 0 ∧
    ∀ L : Frame4 K, IsLagrangian L → F₁ (g.val * L) = c * F₂ L

/-- Stabilizer membership `g ∈ Stab_{Sp(8, K)}(X_F)` of the hyperplane section `{F = 0}`. -/
def InSpStab {K : Type*} [Field K] (F : Frame4 K → K) (g : symplecticGroup (Fin 4) K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ∀ L : Frame4 K, IsLagrangian L → F (g.val * L) = c * F L

/-- Restriction of a Plücker form to the affine graph chart `U ↦ F(graphFrame U)`. -/
def affineEval {K : Type*} [Ring K] (F : Frame4 K → K) (U : Mat4 K) : K :=
  F (graphFrame U)

/-- Global Plücker form `F_M` restricting to `tr(G₀ U) + W_M(U) - (I(M)/4) e₃(G₀ U) - J(M) det U`. -/
def universalForm {K : Type*} [Field K] (M : BinaryQuartic K) (L : Frame4 K) : K :=
  2 * (frameMinor ![0, 1, 2, 4] L - frameMinor ![0, 1, 5, 3] L)
  + M 0 * frameMinor ![4, 1, 6, 3] L
  + 2 * M 1 * (frameMinor ![4, 1, 2, 6] L + frameMinor ![0, 4, 6, 3] L)
  + M 2 * (frameMinor ![4, 1, 2, 7] L + frameMinor ![0, 5, 6, 3] L
      + 2 * frameMinor ![0, 4, 7, 3] L + 2 * frameMinor ![0, 4, 2, 6] L)
  + 2 * M 3 * (frameMinor ![0, 4, 2, 7] L + frameMinor ![0, 5, 2, 6] L)
  + M 4 * frameMinor ![0, 5, 2, 7] L
  - (invI M / 2) * (frameMinor ![3, 5, 6, 7] L + frameMinor ![2, 4, 6, 7] L)
  - invJ M * frameMinor ![4, 5, 6, 7] L

/-- 1. Linear wave equation: `u₁₁ - u₂₂ - u₃₃ - u₄₄ = 0`. -/
def dfWave {K : Type*} [CommRing K] (L : Frame4 K) : K :=
  frameMinor ![4, 1, 2, 3] L - frameMinor ![0, 5, 2, 3] L
    - frameMinor ![0, 1, 6, 3] L - frameMinor ![0, 1, 2, 7] L

/-- 2. Second heavenly equation: `u₁₃ + u₂₄ + u₁₁ u₂₂ - u₁₂² = 0`. -/
def dfSecondHeavenly {K : Type*} [CommRing K] (L : Frame4 K) : K :=
  frameMinor ![0, 1, 4, 3] L + frameMinor ![0, 1, 2, 5] L + frameMinor ![4, 5, 2, 3] L

/-- 3. Modified heavenly equation: `u₁₃ - u₁₂ u₄₄ + u₁₄ u₂₄ = 0`. -/
def dfModifiedHeavenly {K : Type*} [CommRing K] (L : Frame4 K) : K :=
  frameMinor ![0, 1, 4, 3] L - frameMinor ![0, 4, 2, 7] L

/-- 4. First heavenly equation: `u₁₃ u₂₄ - u₁₄ u₂₃ - 1 = 0`. -/
def dfFirstHeavenly {K : Type*} [CommRing K] (L : Frame4 K) : K :=
  frameMinor ![0, 1, 4, 5] L - frameMinor ![0, 1, 2, 3] L

/-- 5. Husain equation: `u₁₁ + u₂₂ + u₁₃ u₂₄ - u₁₄ u₂₃ = 0`. -/
def dfHusain {K : Type*} [CommRing K] (L : Frame4 K) : K :=
  frameMinor ![4, 1, 2, 3] L + frameMinor ![0, 5, 2, 3] L + frameMinor ![0, 1, 4, 5] L

/-- 6. General heavenly equation: `α u₁₂ u₃₄ + β u₁₃ u₂₄ + γ u₁₄ u₂₃ = 0` (`α + β + γ = 0`). -/
def dfGeneralHeavenly {K : Type*} [CommRing K] (α β : K) (L : Frame4 K) : K :=
  α * frameMinor ![0, 4, 2, 6] L + β * frameMinor ![0, 1, 4, 5] L

/-! ## Algebraic jets and the formal three-phase Gibbons–Tsarev test -/

/-- Exact first directional derivative for polynomial functions of degree `≤ 4` over char 0. -/
def deriv1 {K : Type*} [Field K] (f : Mat4 K → K) (U V : Mat4 K) : K :=
  (f (U - (2 : K) • V) - 8 * f (U - V) + 8 * f (U + V) - f (U + (2 : K) • V)) / 12

/-- Exact diagonal second directional derivative `d²f_U(V, V)` for degree `≤ 4`. -/
def deriv2Diag {K : Type*} [Field K] (f : Mat4 K → K) (U V : Mat4 K) : K :=
  (-f (U - (2 : K) • V) + 16 * f (U - V) - 30 * f U + 16 * f (U + V) - f (U + (2 : K) • V)) / 12

/-- Exact polarized second directional derivative `d²f_U(A, B)` for degree `≤ 4`. -/
def deriv2 {K : Type*} [Field K] (f : Mat4 K → K) (U A B : Mat4 K) : K :=
  (deriv2Diag f U (A + B) - deriv2Diag f U A - deriv2Diag f U B) / 2

/-- Exact diagonal third directional derivative `d³f_U(V, V, V)` for degree `≤ 4`. -/
def deriv3Diag {K : Type*} [Field K] (f : Mat4 K → K) (U V : Mat4 K) : K :=
  (-f (U - (2 : K) • V) + 2 * f (U - V) - 2 * f (U + V) + f (U + (2 : K) • V)) / 2

/-- Exact polarized third directional derivative `d³f_U(A, B, C)` for degree `≤ 4`. -/
def deriv3 {K : Type*} [Field K] (f : Mat4 K → K) (U A B C : Mat4 K) : K :=
  (deriv3Diag f U (A + B + C) - deriv3Diag f U (A + B) - deriv3Diag f U (A + C)
    - deriv3Diag f U (B + C) + deriv3Diag f U A + deriv3Diag f U B + deriv3Diag f U C) / 6

/-- Symmetric elementary matrix `(E_{ij} + E_{ji}) / 2`. -/
def symBasis {K : Type*} [Field K] (i j : Fin 4) : Mat4 K :=
  (1 / 2 : K) • (Matrix.single i j 1 + Matrix.single j i 1)

/-- Characteristic symbol matrix `G(U)` with `deriv1 f U V = tr(G(U) V)` for symmetric `V`. -/
def symbolMat {K : Type*} [Field K] (f : Mat4 K → K) (U : Mat4 K) : Mat4 K :=
  Matrix.of fun i j ↦ deriv1 f U (symBasis i j)

/-- Auxiliary vector `w = ⟨y, z⟩_G x - ⟨x, z⟩_G y`. -/
def wVec {K : Type*} [CommRing K] (G : Mat4 K) (x y z : Vec4 K) : Vec4 K :=
  fun i ↦ gDot G y z * x i - gDot G x z * y i

/-- Cleared five-term Gibbons–Tsarev polynomial `P_U(x, y, z)` (Definition 2.2). -/
def gtPoly {K : Type*} [Field K] (f : Mat4 K → K) (U : Mat4 K) (x y z : Vec4 K) : K :=
  let G := symbolMat f U
  let t := gDot G x y
  let r := gDot G x z
  let s := gDot G y z
  let h : Vec4 K → Vec4 K → K := fun u v ↦ deriv2 f U (rankOne u) (rankOne v)
  (-(1 / 2 : K) * h x y * h (wVec G x y z) z
    - t * r * s * deriv3 f U (rankOne x) (rankOne y) (rankOne z)
    + t * s * h x z * deriv2 f U (symOuter x z) (rankOne y)
    + t * r * h y z * deriv2 f U (rankOne x) (symOuter y z)
    - (1 / 2 : K) * t ^ 2 * h x z * h y z)

/-- Vanishing of the cleared Gibbons–Tsarev polynomial at `U = 0` on all null triples. -/
def PassesGTAt0 {K : Type*} [Field K] (F : Frame4 K → K) : Prop :=
  ∀ x y z : Vec4 K,
    gDot (symbolMat (affineEval F) 0) x x = 0 →
    gDot (symbolMat (affineEval F) 0) y y = 0 →
    gDot (symbolMat (affineEval F) 0) z z = 0 →
    gtPoly (affineEval F) 0 x y z = 0

/-- A Lagrangian frame `L` is a nondegenerate point of `{F = 0} ⊂ LG(4, 8)`. -/
def IsNondegenPoint {K : Type*} [Field K] (F : Frame4 K → K) (L : Frame4 K) : Prop :=
  IsLagrangian L ∧ F L = 0 ∧
    ∃ g : symplecticGroup (Fin 4) K,
      Matrix.toRows₂ (g.val * L) = 0 ∧
      (symbolMat (affineEval (spPullback g⁻¹ F)) 0).det ≠ 0

/-- Formal three-phase Gibbons–Tsarev integrability of a Plücker hyperplane section `{F = 0}`
in `LG(4, 8)` (Definition 2.2). -/
def IsGTIntegrable {K : Type*} [Field K] (F : Frame4 K → K) : Prop :=
  IsPluckerForm F ∧
    (∃ L : Frame4 K, IsNondegenPoint F L) ∧
    ∀ L : Frame4 K, IsNondegenPoint F L →
      ∀ g : symplecticGroup (Fin 4) K, Matrix.toRows₂ (g.val * L) = 0 →
        PassesGTAt0 (spPullback g⁻¹ F)

/-- Transitivity of `Stab_{Sp(8, K)}(X_F)` on the nondegenerate locus `X_F^{nd} ⊂ LG(4, 8)`. -/
def IsSpTransitive {K : Type*} [Field K] (F : Frame4 K → K) : Prop :=
  ∀ L₁ L₂ : Frame4 K, IsNondegenPoint F L₁ → IsNondegenPoint F L₂ →
    ∃ h : symplecticGroup (Fin 4) K, InSpStab F h ∧
      ∃ A : Mat4 K, IsUnit A.det ∧ h.val * L₁ = L₂ * A

/-! ## Symplectic Lie algebra `sp(8, K)` and explicit cone symmetries -/

/-- An element `Z = [[α, β], [γ, -αᵀ]]` of the symplectic Lie algebra `sp(8, K)`. -/
@[ext]
structure Sp8Lie (K : Type*) [CommRing K] where
  alpha : Mat4 K
  beta : Mat4 K
  gamma : Mat4 K
  beta_symm : beta.IsSymm
  gamma_symm : gamma.IsSymm

instance {K : Type*} [CommRing K] : Zero (Sp8Lie K) where
  zero := ⟨0, 0, 0, isSymm_zero, isSymm_zero⟩

instance {K : Type*} [CommRing K] : Add (Sp8Lie K) where
  add X Y := ⟨X.alpha + Y.alpha, X.beta + Y.beta, X.gamma + Y.gamma,
    X.beta_symm.add Y.beta_symm, X.gamma_symm.add Y.gamma_symm⟩

instance {K : Type*} [CommRing K] : Neg (Sp8Lie K) where
  neg X := ⟨-X.alpha, -X.beta, -X.gamma, X.beta_symm.neg, X.gamma_symm.neg⟩

instance {K : Type*} [CommRing K] : Sub (Sp8Lie K) where
  sub X Y := ⟨X.alpha - Y.alpha, X.beta - Y.beta, X.gamma - Y.gamma,
    X.beta_symm.sub Y.beta_symm, X.gamma_symm.sub Y.gamma_symm⟩

instance {K : Type*} [CommRing K] : SMul K (Sp8Lie K) where
  smul c X := ⟨c • X.alpha, c • X.beta, c • X.gamma,
    X.beta_symm.smul c, X.gamma_symm.smul c⟩

instance {K : Type*} [CommRing K] : AddCommGroup (Sp8Lie K) where
  add_assoc a b c := by apply Sp8Lie.ext <;> exact add_assoc _ _ _
  zero_add a := by apply Sp8Lie.ext <;> exact zero_add _
  add_zero a := by apply Sp8Lie.ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply Sp8Lie.ext <;> exact neg_add_cancel _
  add_comm a b := by apply Sp8Lie.ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by apply Sp8Lie.ext <;> exact sub_eq_add_neg _ _

instance {K : Type*} [CommRing K] : Module K (Sp8Lie K) where
  one_smul a := by apply Sp8Lie.ext <;> exact one_smul K _
  mul_smul c d a := by apply Sp8Lie.ext <;> exact mul_smul c d _
  smul_zero c := by apply Sp8Lie.ext <;> exact smul_zero c
  smul_add c a b := by apply Sp8Lie.ext <;> exact smul_add c _ _
  add_smul c d a := by apply Sp8Lie.ext <;> exact add_smul c d _
  zero_smul a := by apply Sp8Lie.ext <;> exact zero_smul K _

/-- Build a `4 × 4` matrix from four `2 × 2` blocks `[[P, Q], [S, R]]`. -/
def block4 {K : Type*} (P Q S R : Mat2 K) : Mat4 K :=
  Matrix.of fun i j ↦
    if hi : i.val < 2 then
      if hj : j.val < 2 then P ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else Q ⟨i.val, hi⟩ ⟨j.val - 2, by omega⟩
    else
      if hj : j.val < 2 then S ⟨i.val - 2, by omega⟩ ⟨j.val, hj⟩
      else R ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩

/-- The contracted `2 × 2` symmetric matrix `m_κ`. -/
def mMat {K : Type*} [CommRing K] (M : BinaryQuartic K) (κ : Mat2 K) : Mat2 K :=
  !![M 0 * κ 0 0 + M 1 * (κ 0 1 + κ 1 0) + M 2 * κ 1 1,
     M 1 * κ 0 0 + M 2 * (κ 0 1 + κ 1 0) + M 3 * κ 1 1;
     M 1 * κ 0 0 + M 2 * (κ 0 1 + κ 1 0) + M 3 * κ 1 1,
     M 2 * κ 0 0 + M 3 * (κ 0 1 + κ 1 0) + M 4 * κ 1 1]

/-- The trace-free operator `M̂(κ) = adj(m_κ)` on `Sym₂(K)`. -/
def MhatOp {K : Type*} [CommRing K] (M : BinaryQuartic K) (κ : Mat2 K) : Mat2 K :=
  (mMat M κ).adjugate

/-- Auxiliary `2 × 2` matrix `N_κ = (1/2) ε m_κ`. -/
def NMat {K : Type*} [Field K] (M : BinaryQuartic K) (κ : Mat2 K) : Mat2 K :=
  (1 / 2 : K) • (eps2 * mMat M κ)

/-- Auxiliary `2 × 2` matrix `σ_κ = (1/2) M̂²(κ) - (1/4) I(M) κ`. -/
def sigmaMat {K : Type*} [Field K] (M : BinaryQuartic K) (κ : Mat2 K) : Mat2 K :=
  (1 / 2 : K) • MhatOp M (MhatOp M κ) - (invI M / 4) • κ

/-- Rank-two cone point `U_κ = [[κ, 0], [0, 0]]`. -/
def conePoint {K : Type*} [Zero K] (κ : Mat2 K) : Mat4 K :=
  block4 κ 0 0 0

/-- Explicit `sp(8, K)` cone symmetry `Z_κ` of `F_M` (Proposition 8.2). -/
def coneSymmetry {K : Type*} [Field K] (M : BinaryQuartic K) (κ : Mat2 K)
    (hκ : κ.IsSymm) : Sp8Lie K where
  alpha := (block4 0 (NMat M κ) 0 0).transpose
  beta := block4 0 0 0 (sigmaMat M κ).adjugate
  gamma := conePoint κ
  beta_symm := by
    ext i j
    have h01 : κ 1 0 = κ 0 1 := congrFun (congrFun hκ 0) 1
    fin_cases i <;> fin_cases j <;>
      simp [block4, Matrix.adjugate_fin_two, sigmaMat, MhatOp, mMat, h01]
  gamma_symm := by
    ext i j
    have h01 : κ 1 0 = κ 0 1 := congrFun (congrFun hκ 0) 1
    fin_cases i <;> fin_cases j <;> simp [conePoint, block4, h01]

/-- Infinitesimal action `(Z · F)(U)` of `Z ∈ sp(8, K)` on a Plücker form `F`. -/
def sp8LieAct {K : Type*} [Field K] (Z : Sp8Lie K) (F : Frame4 K → K) (U : Mat4 K) : K :=
  (symbolMat (affineEval F) U *
      (Z.gamma - Z.alpha.transpose * U - U * Z.alpha - U * Z.beta * U)).trace
    + (Z.alpha.trace + (Z.beta * U).trace) * affineEval F U

/-- The Lie-algebra stabilizer `stab_{sp(8, K)}(X_F) = {Z ∈ sp(8, K) | ∃ μ, Z · F = μ F on Sym₄}`. -/
def lieStabSp8 {K : Type*} [Field K] (F : Frame4 K → K) : Submodule K (Sp8Lie K) where
  carrier := { Z | ∃ μ : K, ∀ U : Mat4 K, U.IsSymm → sp8LieAct Z F U = μ * affineEval F U }
  zero_mem' := ⟨0, fun U _ ↦ by
    change (symbolMat (affineEval F) U *
        (0 - (0 : Mat4 K).transpose * U - U * 0 - U * 0 * U)).trace
      + ((0 : Mat4 K).trace + ((0 : Mat4 K) * U).trace) * affineEval F U = 0 * affineEval F U
    simp⟩
  add_mem' := by
    rintro X Y ⟨μ₁, h₁⟩ ⟨μ₂, h₂⟩
    refine ⟨μ₁ + μ₂, fun U hU ↦ ?_⟩
    have h1 := h₁ U hU; have h2 := h₂ U hU
    have hact : sp8LieAct (X + Y) F U = sp8LieAct X F U + sp8LieAct Y F U := by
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
      rw [hmat, mul_add, trace_add, trace_add, hbu]; ring
    rw [hact, h1, h2]; ring
  smul_mem' := by
    rintro c X ⟨μ, hX⟩
    refine ⟨c * μ, fun U hU ↦ ?_⟩
    have h1 := hX U hU
    have hact : sp8LieAct (c • X) F U = c * sp8LieAct X F U := by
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
      simp only [smul_eq_mul]; ring
    rw [hact, h1]; ring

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
