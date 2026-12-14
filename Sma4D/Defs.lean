module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Core definitions for 4D Symplectic Monge–Ampère Algebraic Prolongation

Defines:
- `4 × 4` symmetric matrices, spinor notation on `K⁴ ≃ S ⊗ S'`, standard symbol `G₀`,
- Lagrangian frames `LG(4, 8)` and Plücker minor forms `IsPluckerForm`,
- Binary quartics `M = (m₀, m₁, m₂, m₃, m₄)`, classical invariants `I(M), J(M)`,
  the `GL₂(K)`-action and its infinitesimal action, Petrov types `O, N, III, D, II, I`,
- The half-Weyl form `W_M`, opposite-chirality form `W̃_A`, Ricci-type form `R_S`,
  and the universal normal form `F_M`,
- Exact algebraic jets `deriv1, deriv2, deriv3`, symbol matrix `symbolMat`,
  the cleared three-phase Gibbons–Tsarev polynomial `gtPoly`, nondegenerate points,
  and formal GT-integrability on `LG(4, 8)`,
- The symplectic Lie algebra `Sp8Lie K`, its infinitesimal action on Plücker forms,
  the explicit cone symmetries `Z_κ`, and the six Doubrov–Ferapontov normal forms.
-/

@[expose] public section

namespace Sma4D

open Matrix
open scoped BigOperators

abbrev Mat4 (K : Type*) := Matrix (Fin 4) (Fin 4) K
abbrev Mat2 (K : Type*) := Matrix (Fin 2) (Fin 2) K
abbrev Mat3 (K : Type*) := Matrix (Fin 3) (Fin 3) K
abbrev Vec4 (K : Type*) := Fin 4 → K
abbrev Vec2 (K : Type*) := Fin 2 → K
abbrev Frame4 (K : Type*) := Matrix (Fin 4 ⊕ Fin 4) (Fin 4) K
abbrev BinaryQuartic (K : Type*) := Fin 5 → K

/-! ## Spinors and standard matrices -/

/-- The standard `2 × 2` symplectic form `ε = [[0, 1], [-1, 0]]`. -/
def eps2 {K : Type*} [Ring K] : Mat2 K := !![0, 1; -1, 0]

/-- Symplectic pairing `a · b = a₀ b₁ - a₁ b₀` on `K²`. -/
def spDot {K : Type*} [Ring K] (a b : Vec2 K) : K :=
  a 0 * b 1 - a 1 * b 0

/-- Decomposable spinor vector `a ⊗ a'` in index order `(00', 01', 10', 11')`. -/
def spinVec {K : Type*} [Mul K] (a a' : Vec2 K) : Vec4 K :=
  ![a 0 * a' 0, a 0 * a' 1, a 1 * a' 0, a 1 * a' 1]

/-- Standard split symbol `G₀ = antidiag(1, -1, -1, 1)`, with `tr(G₀ U) = 2(u₁₄ - u₂₃)`. -/
def G0 {K : Type*} [Ring K] : Mat4 K :=
  !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, 0]

/-- Chirality swap `τ` exchanging coordinates `2` and `3` (`Fin 4` indices `1` and `2`). -/
def tauSwap {K : Type*} [Ring K] : Mat4 K :=
  !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]

/-- Bilinear pairing `⟨u, v⟩_G = uᵀ G v`. -/
def gDot {K : Type*} [CommRing K] (G : Mat4 K) (u v : Vec4 K) : K :=
  ∑ i, ∑ j, u i * G i j * v j

/-- Rank-one symmetric matrix `u uᵀ`. -/
def rankOne {K : Type*} [Mul K] (u : Vec4 K) : Mat4 K :=
  Matrix.of fun i j ↦ u i * u j

/-- Symmetric outer product `u ⊙ v = (u vᵀ + v uᵀ) / 2`. -/
def symOuter {K : Type*} [Field K] (u v : Vec4 K) : Mat4 K :=
  Matrix.of fun i j ↦ (1 / 2 : K) * (u i * v j + v i * u j)

/-! ## Binary quartics, classical invariants, and Petrov types -/

/-- Evaluation of a binary quartic `M(v) = m₀ v₀⁴ + 4 m₁ v₀³ v₁ + 6 m₂ v₀² v₁² + 4 m₃ v₀ v₁³ + m₄ v₁⁴`. -/
def quarticEval {K : Type*} [CommRing K] (M : BinaryQuartic K) (v : Vec2 K) : K :=
  M 0 * v 0 ^ 4 + 4 * M 1 * v 0 ^ 3 * v 1 + 6 * M 2 * v 0 ^ 2 * v 1 ^ 2 +
    4 * M 3 * v 0 * v 1 ^ 3 + M 4 * v 1 ^ 4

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

/-- Right composition `(M ∘ B)` on binary quartics, so `quarticEval (quarticComp B M) v = quarticEval M (B.mulVec v)`. -/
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

/-- Infinitesimal `gl(2, K)` action on binary quartics, matching `d/dt|_{t=0} quarticComp (1 + t X) M`. -/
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
  map_add' X Y := by
    ext i; fin_cases i <;> simp [gl2InfAct] <;> ring
  map_smul' c X := by
    ext i; fin_cases i <;> simp [gl2InfAct] <;> ring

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

/-- Representative binary quartics for the five discrete Petrov types and type `I` with modulus `μ`. -/
def repQuartic {K : Type*} [Ring K] : PetrovType → K → BinaryQuartic K
  | .O, _ => ![0, 0, 0, 0, 0]
  | .N, _ => ![1, 0, 0, 0, 0]
  | .III, _ => ![0, 1, 0, 0, 0]
  | .D, _ => ![0, 0, 1, 0, 0]
  | .II, _ => ![1, 0, 1, 0, 0]
  | .I, μ => ![1, 0, μ, 0, 1]

/-- A binary quartic `M` has Petrov type `t` if it lies in the `GL₂(K)`-orbit of the
corresponding canonical representative (for type `I`, with discriminant `1 - 9 μ² ≠ 0`). -/
def HasPetrovType {K : Type*} [Field K] (M : BinaryQuartic K) : PetrovType → Prop
  | .O => GL2Equiv M (repQuartic .O 0)
  | .N => GL2Equiv M (repQuartic .N 0)
  | .III => GL2Equiv M (repQuartic .III 0)
  | .D => GL2Equiv M (repQuartic .D 0)
  | .II => GL2Equiv M (repQuartic .II 0)
  | .I => ∃ μ : K, (1 : K) - 9 * μ ^ 2 ≠ 0 ∧ GL2Equiv M (repQuartic .I μ)

/-! ## Lagrangian Grassmannian `LG(4, 8)` and Plücker minor forms -/

/-- A full-rank isotropic `8 × 4` Lagrangian frame in `K⁸`. -/
def IsLagrangian {K : Type*} [CommRing K] (L : Frame4 K) : Prop :=
  Function.Injective L.mulVec ∧ L.transpose * Matrix.J (Fin 4) K * L = 0

/-- Graph chart embedding `U ↦ (I₄ ; U)ᵀ` of symmetric `4 × 4` matrices into `LG(4, 8)`. -/
def graphFrame {K : Type*} [Ring K] (U : Mat4 K) : Frame4 K :=
  Matrix.fromRows 1 U

/-- Base Lagrangian point `L₀ = (I₄ ; 0)ᵀ`. -/
def baseFrame {K : Type*} [Ring K] : Frame4 K :=
  graphFrame 0

/-- Helper indexing `Fin 8` into `Fin 4 ⊕ Fin 4` (`0..3 ↦ inl 0..3`, `4..7 ↦ inr 0..3`). -/
def rowIdx (k : Fin 8) : Fin 4 ⊕ Fin 4 :=
  if h : k.val < 4 then Sum.inl ⟨k.val, h⟩ else Sum.inr ⟨k.val - 4, by omega⟩

/-- The `4 × 4` minor of an `8 × 4` frame `L` on rows `(r₀, r₁, r₂, r₃) ∈ (Fin 8)⁴`. -/
def frameMinor {K : Type*} [CommRing K] (r : Fin 4 → Fin 8) (L : Frame4 K) : K :=
  (L.submatrix (fun i ↦ rowIdx (r i)) id).det

/-- A function `F : Frame4 K → K` is a Plücker form (`F ∈ Λ⁴(K⁸)*`) if it is a finite
`K`-linear combination of `4 × 4` minors of the `8 × 4` frame. -/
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

/-! ## Universal normal form `F_M` and the six Doubrov–Ferapontov equations -/

/-- Half-Weyl quadratic form `W_M(U)` on `4 × 4` matrices (Equation (13)). -/
def halfWeylForm {K : Type*} [CommRing K] (M : BinaryQuartic K) (U : Mat4 K) : K :=
  M 0 * (U 0 0 * U 2 2 - U 0 2 * U 2 0)
  + 2 * M 1 * (U 0 0 * U 2 3 + U 0 1 * U 2 2 - U 0 2 * U 0 3 - U 0 2 * U 1 2)
  + M 2 * (U 0 0 * U 3 3 + 4 * U 0 1 * U 2 3 + U 1 1 * U 2 2
      - 2 * U 0 2 * U 1 3 - (U 0 3 + U 1 2) ^ 2)
  + 2 * M 3 * (U 0 1 * U 3 3 + U 1 1 * U 2 3 - U 1 3 * (U 0 3 + U 1 2))
  + M 4 * (U 1 1 * U 3 3 - U 1 3 * U 3 1)

/-- Opposite-chirality half-Weyl form `W̃_A(U) = W_A(τᵀ U τ)`. -/
def oppHalfWeylForm {K : Type*} [CommRing K] (A : BinaryQuartic K) (U : Mat4 K) : K :=
  halfWeylForm A (tauSwap.transpose * U * tauSwap)

/-- Ricci-type quadratic minor form `R_S(U) = tr(G₀ U) tr(S U) - tr(G₀ U S U)`. -/
def ricciForm {K : Type*} [CommRing K] (S U : Mat4 K) : K :=
  (G0 * U).trace * (S * U).trace - (G0 * U * S * U).trace

/-- Cubic invariant `e₃(G₀ U) = tr(G₀ adj U)`. -/
def e3G0 {K : Type*} [CommRing K] (U : Mat4 K) : K :=
  (G0 * U.adjugate).trace

/-- Affine universal normal form `F_M(U) = tr(G₀ U) + W_M(U) - (I(M)/4) e₃(G₀ U) - J(M) det U`. -/
def universalAffine {K : Type*} [Field K] (M : BinaryQuartic K) (U : Mat4 K) : K :=
  (G0 * U).trace + halfWeylForm M U - (invI M / 4) * e3G0 U - invJ M * U.det

/-- Global Plücker form `F_M` on `LG(4, 8)` restricting to `universalAffine M` on symmetric graphs. -/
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

/-! ## Purely algebraic jets and the formal three-phase Gibbons–Tsarev test -/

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
in `LG(4, 8)` (Definition 2.2): `F` is a Plücker form with at least one nondegenerate point,
and the cleared GT polynomial vanishes on all null triples at every nondegenerate point. -/
def IsGTIntegrable {K : Type*} [Field K] (F : Frame4 K → K) : Prop :=
  IsPluckerForm F ∧
    (∃ L : Frame4 K, IsNondegenPoint F L) ∧
    ∀ L : Frame4 K, IsNondegenPoint F L →
      ∀ g : symplecticGroup (Fin 4) K, Matrix.toRows₂ (g.val * L) = 0 →
        PassesGTAt0 (spPullback g⁻¹ F)

/-! ## Symplectic Lie algebra `sp(8, K)` and explicit cone symmetries (Proposition 8.2) -/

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

/-- The contracted `2 × 2` symmetric matrix `m_κ` with `(m_κ)_{A'B'} = ∑ M_{A'B'C'D'} κ_{C'D'}`. -/
def mMat {K : Type*} [CommRing K] (M : BinaryQuartic K) (κ : Mat2 K) : Mat2 K :=
  !![M 0 * κ 0 0 + M 1 * (κ 0 1 + κ 1 0) + M 2 * κ 1 1,
     M 1 * κ 0 0 + M 2 * (κ 0 1 + κ 1 0) + M 3 * κ 1 1;
     M 1 * κ 0 0 + M 2 * (κ 0 1 + κ 1 0) + M 3 * κ 1 1,
     M 2 * κ 0 0 + M 3 * (κ 0 1 + κ 1 0) + M 4 * κ 1 1]

/-- The trace-free operator `M̂(κ) = adj(m_κ)` on `Sym₂(K)` (Section 6.1). -/
def MhatOp {K : Type*} [CommRing K] (M : BinaryQuartic K) (κ : Mat2 K) : Mat2 K :=
  (mMat M κ).adjugate

/-- The `3 × 3` matrix of `M̂` in coordinates `(κ₀₀, κ₀₁, κ₁₁)` (Lemma 6.1). -/
def MhatMat {K : Type*} [CommRing K] (M : BinaryQuartic K) : Mat3 K :=
  !![M 2, 2 * M 3, M 4; -M 1, -2 * M 2, -M 3; M 0, 2 * M 1, M 2]

/-- Auxiliary `2 × 2` matrix `N_κ = (1/2) ε m_κ` (Equation (25)). -/
def NMat {K : Type*} [Field K] (M : BinaryQuartic K) (κ : Mat2 K) : Mat2 K :=
  (1 / 2 : K) • (eps2 * mMat M κ)

/-- Auxiliary `2 × 2` matrix `σ_κ = (1/2) M̂²(κ) - (1/4) I(M) κ` (Proposition 8.2). -/
def sigmaMat {K : Type*} [Field K] (M : BinaryQuartic K) (κ : Mat2 K) : Mat2 K :=
  (1 / 2 : K) • MhatOp M (MhatOp M κ) - (invI M / 4) • κ

/-- Rank-two cone point `U_κ = [[κ, 0], [0, 0]]` supported on the `α`-plane `o ⊗ S'`. -/
def conePoint {K : Type*} [Zero K] (κ : Mat2 K) : Mat4 K :=
  block4 κ 0 0 0

/-- Spinor frame `g_κ = [[1, N_κ], [0, 1]]` at the cone point `U_κ` (Equation (25)). -/
def coneFrame {K : Type*} [Field K] (M : BinaryQuartic K) (κ : Mat2 K) : Mat4 K :=
  block4 1 (NMat M κ) 0 1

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

/-- Infinitesimal action `(Z · F)(U) = tr(G(U) (γ - αᵀ U - U α - U β U)) + (tr α + tr(β U)) F(U)`. -/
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
    have h1 := h₁ U hU
    have h2 := h₂ U hU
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
      rw [hmat, mul_add, trace_add, trace_add, hbu]
      ring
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
      simp only [smul_eq_mul]
      ring
    rw [hact, h1]; ring

end Sma4D
