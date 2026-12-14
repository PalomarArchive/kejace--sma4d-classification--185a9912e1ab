module

public import Sma4D.Defs
public import Sma4D.SymplecticCharts
public import Sma4D.GTInvariance
import Sma4D.SpinorCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Algebraic Prolongation of Gibbons–Tsarev Integrable 4D SMA Equations (Theorem 1.1)

This module proves the algebraic prolongation sequence (Sections 4–6 of the manuscript):
- **Proposition 4.1 (`prop_4_1_half_flat`):** second-order half-flatness `A = 0 ∨ M = 0`,
  and chirality normalization via `gTau`.
- **Proposition 5.2 (`prop_5_2_cubic_part`):** third-order determination of the cubic part
  `C = -(I(M)/4) G₀`, plus the unconditional basepoint verification
  `passesGTAt0_universalForm`.
- **Proposition 6.2 & Corollary 6.3 (`cor_6_3_quartic_part`):** fourth-order cone-point
  prolongation forcing `c₄ = -J(M)` (both for `M ≠ 0` at `U_κ = diag(1,1,0,0)` and for
  `M = 0` at `U₀ = diag(1,1,1,0)`).
- **Theorem 1.1 (`thm_1_1_prolongation_normal_form`):** every GT-integrable 4D SMA equation
  over `[Field K] [CharZero K] [IsAlgClosed K]` is `Sp(8, K)`-equivalent to `universalForm M`
  for some binary quartic `M`.
-/

namespace Sma4D

open Matrix

section SpEquivProps

variable {K : Type*} [Field K]

theorem SpEquiv.refl (F : Frame4 K → K) : SpEquiv F F :=
  ⟨1, 1, one_ne_zero, fun L _ ↦ by simp⟩

theorem SpEquiv.symm {F₁ F₂ : Frame4 K → K} (h : SpEquiv F₁ F₂) : SpEquiv F₂ F₁ := by
  rcases h with ⟨g, c, hc, hrel⟩
  refine ⟨g⁻¹, c⁻¹, inv_ne_zero hc, fun L hL ↦ ?_⟩
  have h1 := hrel (g⁻¹.val * L) (isLagrangian_mul_sp g⁻¹ hL)
  have hmul : g.val * (g⁻¹.val * L) = L := by
    have : g.val * g⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel g)
    rw [← Matrix.mul_assoc, this, Matrix.one_mul]
  rw [hmul] at h1
  have := congrArg (c⁻¹ * ·) h1
  simpa [← mul_assoc, inv_mul_cancel₀ hc] using this.symm

theorem SpEquiv.trans {F₁ F₂ F₃ : Frame4 K → K} (h₁₂ : SpEquiv F₁ F₂) (h₂₃ : SpEquiv F₂ F₃) :
    SpEquiv F₁ F₃ := by
  rcases h₁₂ with ⟨g₁, c₁, hc₁, h1⟩
  rcases h₂₃ with ⟨g₂, c₂, hc₂, h2⟩
  refine ⟨g₁ * g₂, c₁ * c₂, mul_ne_zero hc₁ hc₂, fun L hL ↦ ?_⟩
  have hmul : (g₁ * g₂).val * L = g₁.val * (g₂.val * L) := by simp [Matrix.mul_assoc]
  rw [hmul, h1 (g₂.val * L) (isLagrangian_mul_sp g₂ hL), h2 L hL]
  ring

theorem spEquiv_spPullback (F : Frame4 K → K) (g : symplecticGroup (Fin 4) K) :
    SpEquiv F (spPullback g F) :=
  ⟨g, 1, one_ne_zero, fun L _ ↦ by simp [spPullback]⟩

theorem spEquiv_scale (F : Frame4 K → K) {c : K} (hc : c ≠ 0) :
    SpEquiv F (fun L ↦ c * F L) :=
  ⟨1, c⁻¹, inv_ne_zero hc, fun L _ ↦ by simp [← mul_assoc, inv_mul_cancel₀ hc]⟩

theorem IsPluckerForm.smul {F : Frame4 K → K} (hF : IsPluckerForm F) (c : K) :
    IsPluckerForm (fun L ↦ c * F L) := by
  rcases hF with ⟨terms, hterms⟩
  refine ⟨terms.map fun t ↦ (c * t.1, t.2), fun L ↦ ?_⟩
  dsimp only
  rw [hterms L]
  clear hterms
  induction terms with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [mul_add, ← ih]; ring

end SpEquivProps

/-! ## Proposition 4.1: Second-order half-flatness -/

section HalfFlatness

variable {K : Type*} [Field K] [CharZero K]

/-- **Proposition 4.1:** If `F` has zero constant term, symbol `G₀`, and zero Ricci part,
and passes the formal GT test at `U = 0`, then `A = 0 ∨ M = 0`. -/
theorem prop_4_1_half_flat {F : Frame4 K → K}
    {M A : BinaryQuartic K} {C : Mat4 K} {c₄ : K}
    (hF : ∀ U : Mat4 K, U.IsSymm →
      F (graphFrame U) =
        (G0 * U).trace + halfWeylForm M U + oppHalfWeylForm A U
          + (C * U.adjugate).trace + c₄ * U.det)
    (hgt : PassesGTAt0 F) :
    A = 0 ∨ M = 0 := by
  have hF0 : ∀ U : Mat4 K, U.IsSymm →
      F (graphFrame U) =
        0 + (G0 * U).trace + halfWeylForm M U + oppHalfWeylForm A U + ricciForm 0 U
          + (C * U.adjugate).trace + c₄ * U.det := fun U hU ↦ by
    rw [hF U hU]; simp [ricciForm]
  have ⟨_, _, hsym, h2diag, _⟩ := affine_decomp_derivs G0_isSymm hF0
  have h2eq : ∀ X Y : Mat4 K, X.IsSymm → Y.IsSymm →
      deriv2 (affineEval F) 0 X Y =
        deriv2 (halfWeylForm M) 0 X Y + deriv2 (oppHalfWeylForm A) 0 X Y := by
    intro X Y hX hY
    have h2hw : ∀ H : Mat4 K, deriv2Diag (halfWeylForm M) 0 H = 2 * halfWeylForm M H := fun H ↦ by
      have hp : ∀ t : K, halfWeylForm M (0 + t • H) =
          0 + 0 * t + halfWeylForm M H * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 := fun t ↦ by
        rw [zero_add, halfWeylForm_smul]; ring
      exact deriv2Diag_eq_of_poly4 hp
    have h2ow : ∀ H : Mat4 K, deriv2Diag (oppHalfWeylForm A) 0 H = 2 * oppHalfWeylForm A H := fun H ↦ by
      have hp : ∀ t : K, oppHalfWeylForm A (0 + t • H) =
          0 + 0 * t + oppHalfWeylForm A H * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 := fun t ↦ by
        rw [zero_add, oppHalfWeylForm_smul]; ring
      exact deriv2Diag_eq_of_poly4 hp
    simp only [deriv2]
    rw [h2diag (X + Y) (hX.add hY), h2diag X hX, h2diag Y hY,
      h2hw (X + Y), h2hw X, h2hw Y, h2ow (X + Y), h2ow X, h2ow Y]
    simp only [ricciForm, Matrix.zero_mul, Matrix.trace_zero, mul_zero, sub_self, add_zero]
    ring
  have hprod : ∀ a e' : Vec2 K, quarticEval A a * quarticEval M e' = 0 := by
    intro a e'
    by_cases ha : a = 0
    · subst ha; simp [quarticEval]
    · obtain ⟨d, had⟩ : ∃ d : Vec2 K, spDot a d = 1 := by
        by_cases ha0 : a 0 = 0
        · have ha1 : a 1 ≠ 0 := fun h1 ↦ ha (by ext i; fin_cases i <;> simp [ha0, h1])
          exact ⟨![-(a 1)⁻¹, 0], by simp [spDot, ha0, mul_inv_cancel₀ ha1]⟩
        · exact ⟨![0, (a 0)⁻¹], by simp [spDot, mul_inv_cancel₀ ha0]⟩
      let b' : Vec2 K := ![1, 0]
      let c' : Vec2 K := ![0, 1]
      have hbc : spDot b' c' = 1 := by simp [spDot, b', c']
      let x := spinVec a b'
      let y := spinVec a c'
      let z := spinVec d e'
      have hgt0 := hgt x y z
        (by rw [hsym]; exact gDot_spinVec_self a b')
        (by rw [hsym]; exact gDot_spinVec_self a c')
        (by rw [hsym]; exact gDot_spinVec_self d e')
      simp only [gtPoly, hsym] at hgt0
      have ht0 : gDot G0 x y = 0 := by simp [x, y, gDot_spinVec, spDot_self]
      have hw : wVec G0 x y z = -spinVec a e' := by
        simp [x, y, z, wVec_alpha_pair, had, hbc]
      have hrank_neg : ∀ v : Vec4 K, rankOne (-v) = rankOne v := fun v ↦ by
        ext i j; simp [rankOne]
      have hxy : deriv2 (affineEval F) 0 (rankOne x) (rankOne y) = quarticEval A a := by
        rw [h2eq _ _ (rankOne_isSymm x) (rankOne_isSymm y),
          deriv2_halfWeylForm_alpha, deriv2_oppHalfWeylForm_alpha, hbc]
        ring
      have hwz : deriv2 (affineEval F) 0 (rankOne (wVec G0 x y z)) (rankOne z) = quarticEval M e' := by
        rw [hw, hrank_neg, h2eq _ _ (rankOne_isSymm _) (rankOne_isSymm z),
          deriv2_halfWeylForm_beta, deriv2_oppHalfWeylForm_beta, had]
        ring
      rw [ht0, hxy, hwz] at hgt0
      have : -(1 / 2 : K) * (quarticEval A a * quarticEval M e') = 0 := by linear_combination hgt0
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  by_cases hM : ∀ e' : Vec2 K, quarticEval M e' = 0
  · exact Or.inr (binaryQuartic_eq_zero_of_eval hM)
  · push Not at hM
    obtain ⟨e', he'⟩ := hM
    refine Or.inl (binaryQuartic_eq_zero_of_eval fun a ↦ ?_)
    exact (mul_eq_zero.mp (hprod a e')).resolve_right he'

/-- Applying `gTau` (with sign flip `-1`) exchanges `oppHalfWeylForm A` into `halfWeylForm A`
while preserving `G₀` and zero Ricci part. -/
theorem gTau_swap_chiral {F : Frame4 K → K} (hF : IsPluckerForm F)
    {A : BinaryQuartic K} {C : Mat4 K} {c₄ : K} (hC : C.IsSymm)
    (hdecomp : ∀ U : Mat4 K, U.IsSymm →
      F (graphFrame U) =
        (G0 * U).trace + oppHalfWeylForm A U + (C * U.adjugate).trace + c₄ * U.det) :
    let F' : Frame4 K → K := fun L ↦ -spPullback gTau F L
    IsPluckerForm F' ∧ SpEquiv F F' ∧
    ∃ C' : Mat4 K, C'.IsSymm ∧
      ∀ U : Mat4 K, U.IsSymm →
        F' (graphFrame U) =
          (G0 * U).trace + halfWeylForm A U + (C' * U.adjugate).trace + c₄ * U.det := by
  intro F'
  have hF'pl : IsPluckerForm F' := by
    have := (hF.pullback gTau).smul (-1)
    simpa [F'] using this
  have hF'eq : SpEquiv F F' :=
    (spEquiv_spPullback F gTau).trans (by
      simpa [F'] using spEquiv_scale (spPullback gTau F) (neg_ne_zero.mpr one_ne_zero))
  have htau_inv : (tauSwap : Mat4 K)⁻¹ = tauSwap := by
    have hdet : IsUnit (tauSwap : Mat4 K).det := by rw [tauSwap_det]; exact isUnit_one.neg
    calc (tauSwap : Mat4 K)⁻¹ = (tauSwap : Mat4 K)⁻¹ * (tauSwap * tauSwap) := by
          rw [tauSwap_mul_self, Matrix.mul_one]
      _ = ((tauSwap : Mat4 K)⁻¹ * tauSwap) * tauSwap := by rw [Matrix.mul_assoc]
      _ = tauSwap := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hC'sym : (tauSwap * C * tauSwap).IsSymm := by
    show (tauSwap * C * tauSwap).transpose = tauSwap * C * tauSwap
    simp only [Matrix.transpose_mul, tauSwap_isSymm.eq, hC.eq, Matrix.mul_assoc]
  refine ⟨hF'pl, hF'eq, tauSwap * C * tauSwap, hC'sym, fun U hU ↦ ?_⟩
  have hUsym' : (tauSwap * U * tauSwap).IsSymm := by
    show (tauSwap * U * tauSwap).transpose = tauSwap * U * tauSwap
    simp only [Matrix.transpose_mul, tauSwap_isSymm.eq, hU.eq, Matrix.mul_assoc]
  have hval : F' (graphFrame U) = F (graphFrame (tauSwap * U * tauSwap)) := by
    simp only [F', gTau, spPullback_gCongr_graphFrame hF, tauSwap_det, htau_inv, tauSwap_isSymm.eq]
    ring
  rw [hval, hdecomp _ hUsym']
  have htrG : (G0 * (tauSwap * U * tauSwap)).trace = (G0 * U).trace := by
    calc (G0 * (tauSwap * U * tauSwap)).trace
        = ((G0 * tauSwap * U) * tauSwap).trace := by simp only [Matrix.mul_assoc]
      _ = (tauSwap * (G0 * tauSwap * U)).trace := Matrix.trace_mul_comm _ _
      _ = ((tauSwap.transpose * G0 * tauSwap) * U).trace := by
          simp only [tauSwap_isSymm.eq, Matrix.mul_assoc]
      _ = (G0 * U).trace := by rw [tauSwap_G0]
  have hW : oppHalfWeylForm A (tauSwap * U * tauSwap) = halfWeylForm A U := by
    simp only [oppHalfWeylForm, tauSwap_isSymm.eq]
    have hmul : tauSwap * (tauSwap * U * tauSwap) * tauSwap = U := by
      calc tauSwap * (tauSwap * U * tauSwap) * tauSwap
          = (tauSwap * tauSwap) * U * (tauSwap * tauSwap) := by simp only [Matrix.mul_assoc]
        _ = U := by rw [tauSwap_mul_self, Matrix.one_mul, Matrix.mul_one]
    rw [hmul]
  have hadj : (tauSwap * U * tauSwap).adjugate = tauSwap * U.adjugate * tauSwap := by
    have htau_adj : (tauSwap : Mat4 K).adjugate = -tauSwap := by
      have h1 : (tauSwap : Mat4 K) * (tauSwap : Mat4 K).adjugate = -1 := by
        rw [Matrix.mul_adjugate, tauSwap_det, neg_smul, one_smul]
      calc (tauSwap : Mat4 K).adjugate
          = (tauSwap * tauSwap) * (tauSwap : Mat4 K).adjugate := by
            rw [tauSwap_mul_self, Matrix.one_mul]
        _ = tauSwap * (tauSwap * (tauSwap : Mat4 K).adjugate) := by rw [Matrix.mul_assoc]
        _ = -tauSwap := by rw [h1, Matrix.mul_neg, Matrix.mul_one]
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, htau_adj]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have htrC : (C * (tauSwap * U * tauSwap).adjugate).trace =
      (tauSwap * C * tauSwap * U.adjugate).trace := by
    rw [hadj]
    calc (C * (tauSwap * U.adjugate * tauSwap)).trace
        = ((C * tauSwap * U.adjugate) * tauSwap).trace := by simp only [Matrix.mul_assoc]
      _ = (tauSwap * (C * tauSwap * U.adjugate)).trace := Matrix.trace_mul_comm _ _
      _ = (tauSwap * C * tauSwap * U.adjugate).trace := by simp only [Matrix.mul_assoc]
  have hdet : (tauSwap * U * tauSwap).det = U.det := by
    rw [Matrix.det_mul, Matrix.det_mul, tauSwap_det]; ring
  rw [htrG, hW, htrC, hdet]

end HalfFlatness

/-! ## Proposition 5.2: Third-order invariant `I` and `PassesGTAt0 (universalForm M)` -/

section CubicPart

variable {K : Type*} [Field K] [CharZero K]

/-- Exact evaluation of `gtPoly` at `U = 0` on any spinor triple for a half-flat Plücker form:
all four quadratic terms cancel `-(I(M)/4) e₃(G₀ U)` via `binaryQuartic_star_identity`. -/
theorem gtPoly_chiral_spinVec {F : Frame4 K → K}
    {M : BinaryQuartic K} {C : Mat4 K} {c₄ : K}
    (hF : ∀ U : Mat4 K, U.IsSymm →
      F (graphFrame U) =
        (G0 * U).trace + halfWeylForm M U + (C * U.adjugate).trace + c₄ * U.det)
    (a a' b b' c c' : Vec2 K) :
    let x := spinVec a a'
    let y := spinVec b b'
    let z := spinVec c c'
    let C₀ := C + (invI M / 4) • G0
    gtPoly (affineEval F) 0 x y z =
      -(gDot G0 x y * gDot G0 x z * gDot G0 y z) *
        deriv3 (fun U ↦ (C₀ * U.adjugate).trace) 0 (rankOne x) (rankOne y) (rankOne z) := by
  intro x y z C₀
  have hF0 : ∀ U : Mat4 K, U.IsSymm →
      F (graphFrame U) =
        0 + (G0 * U).trace + halfWeylForm M U + oppHalfWeylForm 0 U + ricciForm 0 U
          + (C * U.adjugate).trace + c₄ * U.det := fun U hU ↦ by
    rw [hF U hU]; simp [oppHalfWeylForm, halfWeylForm, ricciForm]
  have ⟨_, _, hsym, h2diag, h3diag⟩ := affine_decomp_derivs G0_isSymm hF0
  have h2eq : ∀ X Y : Mat4 K, X.IsSymm → Y.IsSymm →
      deriv2 (affineEval F) 0 X Y = deriv2 (halfWeylForm M) 0 X Y := fun X Y hX hY ↦ by
    have h2hw : ∀ H : Mat4 K, deriv2Diag (halfWeylForm M) 0 H = 2 * halfWeylForm M H := fun H ↦ by
      have hp : ∀ t : K, halfWeylForm M (0 + t • H) =
          0 + 0 * t + halfWeylForm M H * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 := fun t ↦ by
        rw [zero_add, halfWeylForm_smul]; ring
      exact deriv2Diag_eq_of_poly4 hp
    simp only [deriv2]
    rw [h2diag (X + Y) (hX.add hY), h2diag X hX, h2diag Y hY, h2hw (X + Y), h2hw X, h2hw Y]
    simp [oppHalfWeylForm, halfWeylForm, ricciForm]
  have h3eq : ∀ X Y Z : Mat4 K, X.IsSymm → Y.IsSymm → Z.IsSymm →
      deriv3 (affineEval F) 0 X Y Z =
        -(invI M / 4) * deriv3 e3G0 0 X Y Z
          + deriv3 (fun U ↦ (C₀ * U.adjugate).trace) 0 X Y Z := by
    intro X Y Z hX hY hZ
    have h3tr : ∀ (B : Mat4 K) (H : Mat4 K),
        deriv3Diag (fun U ↦ (B * U.adjugate).trace) 0 H = 6 * (B * H.adjugate).trace := fun B H ↦ by
      have hp : ∀ t : K, (B * (0 + t • H).adjugate).trace =
          0 + 0 * t + 0 * t ^ 2 + (B * H.adjugate).trace * t ^ 3 + 0 * t ^ 4 := fun t ↦ by
        rw [zero_add, trace_adjugate_smul]; ring
      exact deriv3Diag_eq_of_poly4 hp
    have hsplit : ∀ H : Mat4 K, H.IsSymm →
        deriv3Diag (affineEval F) 0 H =
          -(invI M / 4) * deriv3Diag e3G0 0 H
            + deriv3Diag (fun U ↦ (C₀ * U.adjugate).trace) 0 H := fun H hH ↦ by
      rw [h3diag H hH, h3tr C₀ H]
      have he3 : deriv3Diag e3G0 0 H = 6 * (G0 * H.adjugate).trace := h3tr G0 H
      rw [he3]
      have htr : (C₀ * H.adjugate).trace =
          (C * H.adjugate).trace + (invI M / 4) * (G0 * H.adjugate).trace := by
        simp only [C₀, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
          smul_eq_mul]
      rw [htr]; ring
    simp only [deriv3]
    rw [hsplit (X + Y + Z) ((hX.add hY).add hZ), hsplit (X + Y) (hX.add hY),
      hsplit (X + Z) (hX.add hZ), hsplit (Y + Z) (hY.add hZ),
      hsplit X hX, hsplit Y hY, hsplit Z hZ]
    ring
  -- Express w = wVec G0 x y z as a linear combination of spinVecs:
  -- Note by spDot_syzygy: w = spDot b c * spDot b' c' * spinVec a a' - spDot a c * spDot a' c' * spinVec b b'
  -- So expand deriv2 (halfWeylForm M) 0 (rankOne w) (rankOne z) via rankOne_wVec!
  have h2_lin : ∀ (α β γ : K) (A₁ A₂ A₃ B : Mat4 K),
      deriv2 (halfWeylForm M) 0 (α • A₁ - β • A₂ + γ • A₃) B =
        α * deriv2 (halfWeylForm M) 0 A₁ B - β * deriv2 (halfWeylForm M) 0 A₂ B
          + γ * deriv2 (halfWeylForm M) 0 A₃ B := fun α β γ A₁ A₂ A₃ B ↦ by
    have hpol : ∀ U V : Mat4 K, deriv2 (halfWeylForm M) 0 U V = quadPolar (halfWeylForm M) U V := by
      intro U V
      have h2hw : ∀ H : Mat4 K, deriv2Diag (halfWeylForm M) 0 H = 2 * halfWeylForm M H := fun H ↦ by
        have hp : ∀ t : K, halfWeylForm M (0 + t • H) =
            0 + 0 * t + halfWeylForm M H * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 := fun t ↦ by
          rw [zero_add, halfWeylForm_smul]; ring
        exact deriv2Diag_eq_of_poly4 hp
      simp only [deriv2, quadPolar, h2hw]; ring
    rw [hpol, hpol, hpol, hpol, sub_eq_add_neg, ← neg_smul, quadPolar_halfWeyl_add_left,
      quadPolar_halfWeyl_add_left, quadPolar_halfWeyl_smul_left, quadPolar_halfWeyl_smul_left,
      quadPolar_halfWeyl_smul_left]
    ring
  have h2_symm : ∀ U V : Mat4 K, deriv2 (halfWeylForm M) 0 U V = deriv2 (halfWeylForm M) 0 V U := by
    intro U V; simp only [deriv2, add_comm U V]; ring
  simp only [gtPoly, hsym]
  rw [h2eq (rankOne x) (rankOne y) (rankOne_isSymm x) (rankOne_isSymm y),
    h2eq (rankOne (wVec G0 x y z)) (rankOne z) (rankOne_isSymm _) (rankOne_isSymm z),
    h2eq (rankOne x) (rankOne z) (rankOne_isSymm x) (rankOne_isSymm z),
    h2eq (symOuter x z) (rankOne y) (symOuter_isSymm x z) (rankOne_isSymm y),
    h2eq (rankOne y) (rankOne z) (rankOne_isSymm y) (rankOne_isSymm z),
    h2eq (rankOne x) (symOuter y z) (rankOne_isSymm x) (symOuter_isSymm y z),
    h3eq (rankOne x) (rankOne y) (rankOne z) (rankOne_isSymm x) (rankOne_isSymm y) (rankOne_isSymm z),
    rankOne_wVec G0 x y z, h2_lin]
  rw [h2_symm (rankOne x) (symOuter y z)]
  simp only [x, y, z, gDot_spinVec, deriv2_halfWeylForm_spinVec, deriv2_halfWeylForm_symOuter_spinVec,
    deriv3_e3G0_spinVec]
  -- Now apply binaryQuartic_star_identity + spinor syzygy!
  have hstar := binaryQuartic_star_identity M a' b' c'
  have hsyz_M :
      (spDot b' c') ^ 2 * quarticPolar M a' a' c' c'
        - 2 * spDot a' c' * spDot b' c' * quarticPolar M a' b' c' c'
        + (spDot a' c') ^ 2 * quarticPolar M b' b' c' c' =
      (spDot a' b') ^ 2 * quarticPolar M c' c' c' c' := by
    simp only [spDot, quarticPolar_expand]; ring
  have hsym_sp : ∀ u v : Vec2 K, spDot v u = -spDot u v := fun u v ↦ by simp [spDot]; ring
  have h_ca : spDot c a = -spDot a c := hsym_sp a c
  have h_cb : spDot c b = -spDot b c := hsym_sp b c
  have h_ba : spDot b a = -spDot a b := hsym_sp a b
  have h_acbb : quarticPolar M a' c' b' b' = quarticPolar M a' b' b' c' := by
    simp only [quarticPolar_expand]; ring
  have h_bcaa : quarticPolar M b' c' a' a' = quarticPolar M a' a' b' c' := by
    simp only [quarticPolar_expand]; ring
  rw [h_ca, h_cb, h_ba, h_acbb, h_bcaa]
  linear_combination
    -(1 / 2 : K) * (spDot a b * spDot a c * spDot b c) ^ 2 * quarticPolar M a' a' b' b' * hsyz_M
    + (spDot a b * spDot a c * spDot b c) ^ 2 * spDot a' b' * hstar

/-- **Unconditional basepoint GT check:** for EVERY binary quartic `M`, `universalForm M`
passes the formal Gibbons–Tsarev polynomial test at `U = 0`. -/
theorem passesGTAt0_universalForm (M : BinaryQuartic K) :
    PassesGTAt0 (universalForm M) := by
  have hdecomp : ∀ U : Mat4 K, U.IsSymm →
      universalForm M (graphFrame U) =
        (G0 * U).trace + halfWeylForm M U
          + ((-(invI M / 4) • G0) * U.adjugate).trace + (-invJ M) * U.det := fun U hU ↦ by
    rw [universalForm_graphFrame M hU, universalAffine]
    simp only [e3G0, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  have hdecomp0 : ∀ U : Mat4 K, U.IsSymm →
      universalForm M (graphFrame U) =
        0 + (G0 * U).trace + halfWeylForm M U + oppHalfWeylForm 0 U + ricciForm 0 U
          + ((-(invI M / 4) • G0) * U.adjugate).trace + (-invJ M) * U.det := fun U hU ↦ by
    rw [hdecomp U hU]; simp [oppHalfWeylForm, halfWeylForm, ricciForm]
  have ⟨_, _, hsym, _, _⟩ := affine_decomp_derivs G0_isSymm hdecomp0
  intro x y z hx hy hz
  rw [hsym] at hx hy hz
  obtain ⟨a, a', rfl⟩ := (gDot_G0_self_eq_zero_iff x).mp hx
  obtain ⟨b, b', rfl⟩ := (gDot_G0_self_eq_zero_iff y).mp hy
  obtain ⟨c, c', rfl⟩ := (gDot_G0_self_eq_zero_iff z).mp hz
  rw [gtPoly_chiral_spinVec hdecomp a a' b b' c c']
  have hC0 : -(invI M / 4) • (G0 : Mat4 K) + (invI M / 4) • G0 = 0 := by
    rw [neg_smul, neg_add_cancel]
  rw [hC0]
  simp [deriv3, deriv3Diag]

omit [CharZero K] in
/-- A sum of two rank-1 matrices in `4×4` has rank `≤ 2`, hence vanishing adjugate. -/
theorem adjugate_rankOne_add_rankOne (u v : Vec4 K) :
    (rankOne u + rankOne v).adjugate = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_apply, Matrix.updateRow_apply, det_fin_four, rankOne] <;> ring

omit [CharZero K] in
theorem adjugate_rankOne (u : Vec4 K) : (rankOne u).adjugate = 0 := by
  have h := adjugate_rankOne_add_rankOne u 0
  have h0 : rankOne (0 : Vec4 K) = 0 := by ext i j; simp [rankOne]
  simpa [h0] using h

private theorem adj_T0 {K : Type*} [CommRing K] :
    (rankOne (spinVec (![1, 0] : Vec2 K) ![1, 0]) + rankOne (spinVec ![0, 1] ![0, 1]) +
      rankOne (spinVec ![1, 1] ![1, 1])).adjugate = rankOne ![0, 1, -1, 0] := by
  have hA : rankOne (spinVec (![1, 0] : Vec2 K) ![1, 0]) + rankOne (spinVec ![0, 1] ![0, 1]) +
      rankOne (spinVec ![1, 1] ![1, 1]) = !![2, 1, 1, 1; 1, 1, 1, 1; 1, 1, 1, 1; 1, 1, 1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rankOne, spinVec] <;> norm_num
  rw [hA]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_apply, Matrix.updateRow_apply, det_fin_four, rankOne] <;> norm_num

private theorem adj_T1 {K : Type*} [CommRing K] :
    (rankOne (spinVec (![1, 0] : Vec2 K) ![1, 0]) + rankOne (spinVec ![0, 1] ![0, 1]) +
      rankOne (spinVec ![1, 1] ![1, -1])).adjugate = rankOne ![0, 1, 1, 0] := by
  have hA : rankOne (spinVec (![1, 0] : Vec2 K) ![1, 0]) + rankOne (spinVec ![0, 1] ![0, 1]) +
      rankOne (spinVec ![1, 1] ![1, -1]) = !![2, -1, 1, -1; -1, 1, -1, 1; 1, -1, 1, -1; -1, 1, -1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rankOne, spinVec] <;> norm_num
  rw [hA]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_apply, Matrix.updateRow_apply, det_fin_four, rankOne] <;> norm_num

private theorem adj_T2 {K : Type*} [CommRing K] :
    (rankOne (spinVec (![1, 0] : Vec2 K) ![1, 0]) + rankOne (spinVec ![0, 1] ![0, 1]) +
      rankOne (spinVec ![1, 1] ![2, 1])).adjugate = rankOne ![0, 2, -1, 0] := by
  have hA : rankOne (spinVec (![1, 0] : Vec2 K) ![1, 0]) + rankOne (spinVec ![0, 1] ![0, 1]) +
      rankOne (spinVec ![1, 1] ![2, 1]) = !![5, 2, 4, 2; 2, 1, 2, 1; 4, 2, 4, 2; 2, 1, 2, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rankOne, spinVec] <;> norm_num
  rw [hA]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_apply, Matrix.updateRow_apply, det_fin_four, rankOne] <;> norm_num

private theorem adj_T3 {K : Type*} [CommRing K] :
    (rankOne (spinVec (![1, 0] : Vec2 K) ![1, 0]) + rankOne (spinVec ![0, 1] ![1, 1]) +
      rankOne (spinVec ![1, 1] ![0, 1])).adjugate = rankOne ![0, 1, 1, -1] := by
  have hA : rankOne (spinVec (![1, 0] : Vec2 K) ![1, 0]) + rankOne (spinVec ![0, 1] ![1, 1]) +
      rankOne (spinVec ![1, 1] ![0, 1]) = !![1, 0, 0, 0; 0, 1, 0, 1; 0, 0, 1, 1; 0, 1, 1, 2] := by
    ext i j; (fin_cases i <;> fin_cases j <;> simp [rankOne, spinVec]); norm_num
  rw [hA]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_apply, Matrix.updateRow_apply, det_fin_four, rankOne] <;> norm_num

private theorem adj_T4 {K : Type*} [CommRing K] :
    (rankOne (spinVec (![1, 0] : Vec2 K) ![1, 0]) + rankOne (spinVec ![0, 1] ![1, 1]) +
      rankOne (spinVec ![1, 1] ![1, -1])).adjugate = rankOne ![0, 2, 1, -1] := by
  have hA : rankOne (spinVec (![1, 0] : Vec2 K) ![1, 0]) + rankOne (spinVec ![0, 1] ![1, 1]) +
      rankOne (spinVec ![1, 1] ![1, -1]) = !![2, -1, 1, -1; -1, 1, -1, 1; 1, -1, 2, 0; -1, 1, 0, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rankOne, spinVec] <;> norm_num
  rw [hA]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_apply, Matrix.updateRow_apply, det_fin_four, rankOne] <;> norm_num

private theorem adj_T5 {K : Type*} [CommRing K] :
    (rankOne (spinVec (![1, 0] : Vec2 K) ![1, 0]) + rankOne (spinVec ![0, 1] ![1, -1]) +
      rankOne (spinVec ![1, 1] ![0, 1])).adjugate = rankOne ![0, 1, -1, -1] := by
  have hA : rankOne (spinVec (![1, 0] : Vec2 K) ![1, 0]) + rankOne (spinVec ![0, 1] ![1, -1]) +
      rankOne (spinVec ![1, 1] ![0, 1]) = !![1, 0, 0, 0; 0, 1, 0, 1; 0, 0, 1, -1; 0, 1, -1, 2] := by
    ext i j; (fin_cases i <;> fin_cases j <;> simp [rankOne, spinVec]); norm_num
  rw [hA]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_apply, Matrix.updateRow_apply, det_fin_four, rankOne] <;> norm_num

private theorem adj_T6 {K : Type*} [CommRing K] :
    (rankOne (spinVec (![1, 0] : Vec2 K) ![0, 1]) + rankOne (spinVec ![0, 1] ![1, 0]) +
      rankOne (spinVec ![1, 1] ![1, 1])).adjugate = rankOne ![1, 0, 0, -1] := by
  have hA : rankOne (spinVec (![1, 0] : Vec2 K) ![0, 1]) + rankOne (spinVec ![0, 1] ![1, 0]) +
      rankOne (spinVec ![1, 1] ![1, 1]) = !![1, 1, 1, 1; 1, 2, 1, 1; 1, 1, 2, 1; 1, 1, 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rankOne, spinVec] <;> norm_num
  rw [hA]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_apply, Matrix.updateRow_apply, det_fin_four, rankOne] <;> norm_num

private theorem adj_T7 {K : Type*} [CommRing K] :
    (rankOne (spinVec (![1, 0] : Vec2 K) ![0, 1]) + rankOne (spinVec ![0, 1] ![1, 0]) +
      rankOne (spinVec ![1, 1] ![1, -1])).adjugate = rankOne ![1, 0, 0, 1] := by
  have hA : rankOne (spinVec (![1, 0] : Vec2 K) ![0, 1]) + rankOne (spinVec ![0, 1] ![1, 0]) +
      rankOne (spinVec ![1, 1] ![1, -1]) = !![1, -1, 1, -1; -1, 2, -1, 1; 1, -1, 2, -1; -1, 1, -1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rankOne, spinVec] <;> norm_num
  rw [hA]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_apply, Matrix.updateRow_apply, det_fin_four, rankOne] <;> norm_num

private theorem adj_T8 {K : Type*} [CommRing K] :
    (rankOne (spinVec (![1, 0] : Vec2 K) ![0, 1]) + rankOne (spinVec ![0, 1] ![1, 1]) +
      rankOne (spinVec ![1, 1] ![1, 0])).adjugate = rankOne ![1, 0, -1, 1] := by
  have hA : rankOne (spinVec (![1, 0] : Vec2 K) ![0, 1]) + rankOne (spinVec ![0, 1] ![1, 1]) +
      rankOne (spinVec ![1, 1] ![1, 0]) = !![1, 0, 1, 0; 0, 1, 0, 0; 1, 0, 2, 1; 0, 0, 1, 1] := by
    ext i j; (fin_cases i <;> fin_cases j <;> simp [rankOne, spinVec]); norm_num
  rw [hA]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_apply, Matrix.updateRow_apply, det_fin_four, rankOne] <;> norm_num

private theorem adj_T9 {K : Type*} [CommRing K] :
    (rankOne (spinVec (![1, 0] : Vec2 K) ![1, 1]) + rankOne (spinVec ![0, 1] ![1, 0]) +
      rankOne (spinVec ![1, 1] ![0, 1])).adjugate = rankOne ![1, -1, 0, 1] := by
  have hA : rankOne (spinVec (![1, 0] : Vec2 K) ![1, 1]) + rankOne (spinVec ![0, 1] ![1, 0]) +
      rankOne (spinVec ![1, 1] ![0, 1]) = !![1, 1, 0, 0; 1, 2, 0, 1; 0, 0, 1, 0; 0, 1, 0, 1] := by
    ext i j; (fin_cases i <;> fin_cases j <;> simp [rankOne, spinVec]); norm_num
  rw [hA]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_apply, Matrix.updateRow_apply, det_fin_four, rankOne] <;> norm_num

/-- **Proposition 5.2:** If a half-flat Plücker form `F` passes the formal GT test at `U = 0`,
then its cubic tensor is uniquely determined: `C = -(I(M)/4) G₀`. -/
theorem prop_5_2_cubic_part {F : Frame4 K → K}
    {M : BinaryQuartic K} {C : Mat4 K} {c₄ : K} (hC : C.IsSymm)
    (hF : ∀ U : Mat4 K, U.IsSymm →
      F (graphFrame U) =
        (G0 * U).trace + halfWeylForm M U + (C * U.adjugate).trace + c₄ * U.det)
    (hgt : PassesGTAt0 F) :
    C = -(invI M / 4) • G0 := by
  have hF0 : ∀ U : Mat4 K, U.IsSymm →
      F (graphFrame U) =
        0 + (G0 * U).trace + halfWeylForm M U + oppHalfWeylForm 0 U + ricciForm 0 U
          + (C * U.adjugate).trace + c₄ * U.det := fun U hU ↦ by
    rw [hF U hU]; simp [oppHalfWeylForm, halfWeylForm, ricciForm]
  have ⟨_, _, hsym, _, _⟩ := affine_decomp_derivs G0_isSymm hF0
  set C₀ : Mat4 K := C + (invI M / 4) • G0
  have hC₀sym : C₀.IsSymm := hC.add (G0_isSymm.smul _)
  have hd3_eval : ∀ (u v w : Vec4 K),
      deriv3 (fun U ↦ (C₀ * U.adjugate).trace) 0 (rankOne u) (rankOne v) (rankOne w) =
        (C₀ * (rankOne u + rankOne v + rankOne w).adjugate).trace := by
    intro u v w
    have h3tr : ∀ H : Mat4 K,
        deriv3Diag (fun U ↦ (C₀ * U.adjugate).trace) 0 H = 6 * (C₀ * H.adjugate).trace := fun H ↦ by
      have hp : ∀ t : K, (C₀ * (0 + t • H).adjugate).trace =
          0 + 0 * t + 0 * t ^ 2 + (C₀ * H.adjugate).trace * t ^ 3 + 0 * t ^ 4 := fun t ↦ by
        rw [zero_add, trace_adjugate_smul]; ring
      exact deriv3Diag_eq_of_poly4 hp
    simp only [deriv3, h3tr, adjugate_rankOne_add_rankOne, adjugate_rankOne, Matrix.mul_zero,
      Matrix.trace_zero]
    ring
  have hvan : ∀ a a' b b' c c' : Vec2 K,
      spDot a b ≠ 0 → spDot a' b' ≠ 0 →
      spDot a c ≠ 0 → spDot a' c' ≠ 0 →
      spDot b c ≠ 0 → spDot b' c' ≠ 0 →
      (C₀ * (rankOne (spinVec a a') + rankOne (spinVec b b') + rankOne (spinVec c c')).adjugate).trace = 0 := by
    intro a a' b b' c c' hab hab' hac hac' hbc hbc'
    have h := hgt (spinVec a a') (spinVec b b') (spinVec c c')
      (by rw [hsym]; exact gDot_spinVec_self a a')
      (by rw [hsym]; exact gDot_spinVec_self b b')
      (by rw [hsym]; exact gDot_spinVec_self c c')
    rw [gtPoly_chiral_spinVec hF a a' b b' c c', hd3_eval] at h
    have hcoeff : -(gDot G0 (spinVec a a') (spinVec b b') * gDot G0 (spinVec a a') (spinVec c c') *
        gDot G0 (spinVec b b') (spinVec c c')) ≠ 0 := by
      simp only [gDot_spinVec]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hab hab') (mul_ne_zero hac hac'))
        (mul_ne_zero hbc hbc'))
    exact (mul_eq_zero.mp h).resolve_left hcoeff
  have hs01 : C₀ 1 0 = C₀ 0 1 := congrFun (congrFun hC₀sym 0) 1
  have hs02 : C₀ 2 0 = C₀ 0 2 := congrFun (congrFun hC₀sym 0) 2
  have hs03 : C₀ 3 0 = C₀ 0 3 := congrFun (congrFun hC₀sym 0) 3
  have hs12 : C₀ 2 1 = C₀ 1 2 := congrFun (congrFun hC₀sym 1) 2
  have hs13 : C₀ 3 1 = C₀ 1 3 := congrFun (congrFun hC₀sym 1) 3
  have hs23 : C₀ 3 2 = C₀ 2 3 := congrFun (congrFun hC₀sym 2) 3
  have htr_rankOne : ∀ v : Vec4 K,
      (C₀ * rankOne v).trace =
        C₀ 0 0 * v 0 ^ 2 + C₀ 1 1 * v 1 ^ 2 + C₀ 2 2 * v 2 ^ 2 + C₀ 3 3 * v 3 ^ 2
        + 2 * C₀ 0 1 * v 0 * v 1 + 2 * C₀ 0 2 * v 0 * v 2 + 2 * C₀ 0 3 * v 0 * v 3
        + 2 * C₀ 1 2 * v 1 * v 2 + 2 * C₀ 1 3 * v 1 * v 3 + 2 * C₀ 2 3 * v 2 * v 3 := fun v ↦ by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, rankOne,
      Matrix.of_apply, hs01, hs02, hs03, hs12, hs13, hs23]
    ring
  have h0 : C₀ 1 1 - 2 * C₀ 1 2 + C₀ 2 2 = 0 := by
    have h := hvan ![1, 0] ![1, 0] ![0, 1] ![0, 1] ![1, 1] ![1, 1]
      (by simp [spDot]) (by simp [spDot]) (by simp [spDot]) (by simp [spDot])
      (by simp [spDot]) (by simp [spDot])
    rw [adj_T0, htr_rankOne] at h; simp at h; linear_combination h
  have h1 : C₀ 1 1 + 2 * C₀ 1 2 + C₀ 2 2 = 0 := by
    have h := hvan ![1, 0] ![1, 0] ![0, 1] ![0, 1] ![1, 1] ![1, -1]
      (by simp [spDot]) (by simp [spDot]) (by simp [spDot]) (by simp [spDot])
      (by simp [spDot]) (by simp [spDot])
    rw [adj_T1, htr_rankOne] at h; simp at h; linear_combination h
  have h2 : 4 * C₀ 1 1 - 4 * C₀ 1 2 + C₀ 2 2 = 0 := by
    have h := hvan ![1, 0] ![1, 0] ![0, 1] ![0, 1] ![1, 1] ![2, 1]
      (by simp [spDot]) (by simp [spDot]) (by simp [spDot]) (by simp [spDot])
      (by simp [spDot]) (by simp [spDot])
    rw [adj_T2, htr_rankOne] at h; simp at h; linear_combination h
  have h3 : C₀ 1 1 + 2 * C₀ 1 2 - 2 * C₀ 1 3 + C₀ 2 2 - 2 * C₀ 2 3 + C₀ 3 3 = 0 := by
    have h := hvan ![1, 0] ![1, 0] ![0, 1] ![1, 1] ![1, 1] ![0, 1]
      (by simp [spDot]) (by simp [spDot]) (by simp [spDot]) (by simp [spDot])
      (by simp [spDot]) (by simp [spDot])
    rw [adj_T3, htr_rankOne] at h; simp at h; linear_combination h
  have h4 : 4 * C₀ 1 1 + 4 * C₀ 1 2 - 4 * C₀ 1 3 + C₀ 2 2 - 2 * C₀ 2 3 + C₀ 3 3 = 0 := by
    have h := hvan ![1, 0] ![1, 0] ![0, 1] ![1, 1] ![1, 1] ![1, -1]
      (by simp [spDot]) (by simp [spDot]) (by simp [spDot]) (by simp [spDot])
      (by simp [spDot]) (by simp [spDot]; norm_num)
    rw [adj_T4, htr_rankOne] at h; simp at h; linear_combination h
  have h5 : C₀ 1 1 - 2 * C₀ 1 2 - 2 * C₀ 1 3 + C₀ 2 2 + 2 * C₀ 2 3 + C₀ 3 3 = 0 := by
    have h := hvan ![1, 0] ![1, 0] ![0, 1] ![1, -1] ![1, 1] ![0, 1]
      (by simp [spDot]) (by simp [spDot]) (by simp [spDot]) (by simp [spDot])
      (by simp [spDot]) (by simp [spDot])
    rw [adj_T5, htr_rankOne] at h; simp at h; linear_combination h
  have h6 : C₀ 0 0 - 2 * C₀ 0 3 + C₀ 3 3 = 0 := by
    have h := hvan ![1, 0] ![0, 1] ![0, 1] ![1, 0] ![1, 1] ![1, 1]
      (by simp [spDot]) (by simp [spDot]) (by simp [spDot]) (by simp [spDot])
      (by simp [spDot]) (by simp [spDot])
    rw [adj_T6, htr_rankOne] at h; simp at h; linear_combination h
  have h7 : C₀ 0 0 + 2 * C₀ 0 3 + C₀ 3 3 = 0 := by
    have h := hvan ![1, 0] ![0, 1] ![0, 1] ![1, 0] ![1, 1] ![1, -1]
      (by simp [spDot]) (by simp [spDot]) (by simp [spDot]) (by simp [spDot])
      (by simp [spDot]) (by simp [spDot])
    rw [adj_T7, htr_rankOne] at h; simp at h; linear_combination h
  have h8 : C₀ 0 0 - 2 * C₀ 0 2 + 2 * C₀ 0 3 + C₀ 2 2 - 2 * C₀ 2 3 + C₀ 3 3 = 0 := by
    have h := hvan ![1, 0] ![0, 1] ![0, 1] ![1, 1] ![1, 1] ![1, 0]
      (by simp [spDot]) (by simp [spDot]) (by simp [spDot]) (by simp [spDot])
      (by simp [spDot]) (by simp [spDot])
    rw [adj_T8, htr_rankOne] at h; simp at h; linear_combination h
  have h9 : C₀ 0 0 - 2 * C₀ 0 1 + 2 * C₀ 0 3 + C₀ 1 1 - 2 * C₀ 1 3 + C₀ 3 3 = 0 := by
    have h := hvan ![1, 0] ![1, 1] ![0, 1] ![1, 0] ![1, 1] ![0, 1]
      (by simp [spDot]) (by simp [spDot]) (by simp [spDot]) (by simp [spDot])
      (by simp [spDot]) (by simp [spDot])
    rw [adj_T9, htr_rankOne] at h; simp at h; linear_combination h
  have hc00 : C₀ 0 0 = 0 := by
    linear_combination (5 / 2 : K) * h0 - (1 / 2 : K) * h1 - h2 - (3 / 2 : K) * h3 + h4
      - (1 / 2 : K) * h5 + (1 / 2 : K) * h6 + (1 / 2 : K) * h7
  have hc01 : C₀ 0 1 = 0 := by
    linear_combination (3 / 4 : K) * h0 - (5 / 12 : K) * h1 - (1 / 3 : K) * h2
      - (1 / 2 : K) * h3 + (1 / 2 : K) * h4 + (1 / 2 : K) * h7 - (1 / 2 : K) * h9
  have hc02 : C₀ 0 2 = 0 := by
    linear_combination (3 / 4 : K) * h0 - (1 / 12 : K) * h1 - (1 / 6 : K) * h2
      + (1 / 4 : K) * h3 - (1 / 4 : K) * h5 + (1 / 2 : K) * h7 - (1 / 2 : K) * h8
  have hc03 : C₀ 0 3 = 0 := by
    linear_combination -(1 / 4 : K) * h6 + (1 / 4 : K) * h7
  have hc11 : C₀ 1 1 = 0 := by
    linear_combination -(1 / 2 : K) * h0 + (1 / 6 : K) * h1 + (1 / 3 : K) * h2
  have hc12 : C₀ 1 2 = 0 := by
    linear_combination -(1 / 4 : K) * h0 + (1 / 4 : K) * h1
  have hc13 : C₀ 1 3 = 0 := by
    linear_combination -h0 + (1 / 2 : K) * h1 + (1 / 2 : K) * h2 + (1 / 2 : K) * h3
      - (1 / 2 : K) * h4
  have hc22 : C₀ 2 2 = 0 := by
    linear_combination h0 + (1 / 3 : K) * h1 - (1 / 3 : K) * h2
  have hc23 : C₀ 2 3 = 0 := by
    linear_combination -(1 / 4 : K) * h0 + (1 / 4 : K) * h1 - (1 / 4 : K) * h3
      + (1 / 4 : K) * h5
  have hc33 : C₀ 3 3 = 0 := by
    linear_combination -(5 / 2 : K) * h0 + (1 / 2 : K) * h1 + h2 + (3 / 2 : K) * h3
      - h4 + (1 / 2 : K) * h5
  have hC₀_zero : C₀ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simpa only [Matrix.zero_apply] using
        (by first | exact hc00 | exact hc01 | exact hc02 | exact hc03
                  | exact hc11 | exact hc12 | exact hc13 | exact hc22 | exact hc23 | exact hc33
                  | exact hs01.trans hc01 | exact hs02.trans hc02 | exact hs03.trans hc03
                  | exact hs12.trans hc12 | exact hs13.trans hc13 | exact hs23.trans hc23)
  have h1 : C = C₀ - (invI M / 4) • G0 := by simp [C₀]
  rw [h1, hC₀_zero, zero_sub, neg_smul]

end CubicPart

/-! ## Proposition 6.2 & Corollary 6.3: Fourth-order cone-point prolongation -/

section FourthOrder

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Translation helper: `spPullback (gTranslate U₀ hU₀) F (graphFrame H) = F (graphFrame (U₀ + H))`. -/
theorem spPullback_gTranslate_graphFrame (F : Frame4 K → K) {U₀ : Mat4 K} (hU₀ : U₀.IsSymm)
    (H : Mat4 K) :
    spPullback (gTranslate U₀ hU₀) F (graphFrame H) = F (graphFrame (U₀ + H)) := by
  rw [spPullback, gTranslate_mul_graphFrame, add_comm H U₀]

omit [CharZero K] in
/-- `gTranslate (-U₀)` moves `graphFrame U₀` to `baseFrame`. -/
theorem gTranslate_neg_moves_to_baseFrame {U₀ : Mat4 K} (hU₀ : U₀.IsSymm) :
    Matrix.toRows₂ ((gTranslate (-U₀) hU₀.neg).val * graphFrame U₀) = 0 := by
  rw [gTranslate_mul_graphFrame, add_neg_cancel]
  ext i j; simp [graphFrame, Matrix.toRows₂, Matrix.fromRows_apply_inr]

omit [CharZero K] in
theorem gTranslate_neg_inv {U₀ : Mat4 K} (hU₀ : U₀.IsSymm) :
    (gTranslate (-U₀) hU₀.neg)⁻¹ = gTranslate U₀ hU₀ := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  change (gTranslate (-U₀) hU₀.neg).val * (gTranslate U₀ hU₀).val = 1
  simp [gTranslate, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

omit [CharZero K] in
/-- Helper: computing `deriv1`, `deriv2`, `deriv3` at `U₀` via `gTranslate U₀`. -/
theorem deriv1_translate (F : Frame4 K → K) {U₀ : Mat4 K} (hU₀ : U₀.IsSymm) (H : Mat4 K) :
    deriv1 (affineEval (spPullback (gTranslate U₀ hU₀) F)) 0 H = deriv1 (affineEval F) U₀ H := by
  simp only [deriv1, affineEval, spPullback_gTranslate_graphFrame, zero_add, sub_eq_add_neg]

omit [CharZero K] in
theorem deriv2Diag_translate (F : Frame4 K → K) {U₀ : Mat4 K} (hU₀ : U₀.IsSymm) (H : Mat4 K) :
    deriv2Diag (affineEval (spPullback (gTranslate U₀ hU₀) F)) 0 H =
      deriv2Diag (affineEval F) U₀ H := by
  simp only [deriv2Diag, affineEval, spPullback_gTranslate_graphFrame, zero_add, add_zero,
    sub_eq_add_neg]

omit [CharZero K] in
theorem deriv2_translate (F : Frame4 K → K) {U₀ : Mat4 K} (hU₀ : U₀.IsSymm) (A B : Mat4 K) :
    deriv2 (affineEval (spPullback (gTranslate U₀ hU₀) F)) 0 A B =
      deriv2 (affineEval F) U₀ A B := by
  simp only [deriv2, deriv2Diag_translate]

omit [CharZero K] in
theorem deriv3Diag_translate (F : Frame4 K → K) {U₀ : Mat4 K} (hU₀ : U₀.IsSymm) (H : Mat4 K) :
    deriv3Diag (affineEval (spPullback (gTranslate U₀ hU₀) F)) 0 H =
      deriv3Diag (affineEval F) U₀ H := by
  simp only [deriv3Diag, affineEval, spPullback_gTranslate_graphFrame, zero_add, sub_eq_add_neg]

omit [CharZero K] in
theorem deriv3_translate (F : Frame4 K → K) {U₀ : Mat4 K} (hU₀ : U₀.IsSymm) (A B C : Mat4 K) :
    deriv3 (affineEval (spPullback (gTranslate U₀ hU₀) F)) 0 A B C =
      deriv3 (affineEval F) U₀ A B C := by
  simp only [deriv3, deriv3Diag_translate]

omit [CharZero K] in
theorem symbolMat_translate (F : Frame4 K → K) {U₀ : Mat4 K} (hU₀ : U₀.IsSymm) :
    symbolMat (affineEval (spPullback (gTranslate U₀ hU₀) F)) 0 = symbolMat (affineEval F) U₀ := by
  ext i j; simp only [symbolMat, Matrix.of_apply, deriv1_translate]

/-- Case `M = 0` of Corollary 6.3: evaluating GT at `U₀ = diag(1, 1, 1, 0)` forces `c₄ = 0`. -/
private theorem cor_6_3_zero {F : Frame4 K → K} (hGT : IsGTIntegrable F) {c₄ : K}
    (hF0 : ∀ U : Mat4 K, U.IsSymm → F (graphFrame U) = (G0 * U).trace + c₄ * U.det) :
    c₄ = 0 := by
  let U₀ : Mat4 K := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
  have hU₀ : U₀.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₀]
  have hFU₀ : F (graphFrame U₀) = 0 := by
    rw [hF0 U₀ hU₀]
    simp [U₀, G0_trace_mul, det_fin_four]
  let q2 : Mat4 K → K := fun H ↦
    (H 0 0 + H 1 1 + H 2 2) * H 3 3 - H 0 3 * H 3 0 - H 1 3 * H 3 1 - H 2 3 * H 3 2
  let q3 : Mat4 K → K := fun H ↦
    (H 0 0 * H 1 1 - H 0 1 * H 1 0 + H 0 0 * H 2 2 - H 0 2 * H 2 0 + H 1 1 * H 2 2 - H 1 2 * H 2 1) * H 3 3
    - (H 0 0 * H 1 3 * H 3 1 + H 0 0 * H 2 3 * H 3 2 + H 1 1 * H 0 3 * H 3 0 + H 1 1 * H 2 3 * H 3 2
       + H 2 2 * H 0 3 * H 3 0 + H 2 2 * H 1 3 * H 3 1)
    + (H 0 1 * H 1 3 * H 3 0 + H 1 0 * H 0 3 * H 3 1 + H 0 2 * H 2 3 * H 3 0 + H 2 0 * H 0 3 * H 3 2
       + H 1 2 * H 2 3 * H 3 1 + H 2 1 * H 1 3 * H 3 2)
  have hpoly_U₀ : ∀ (H : Mat4 K), H.IsSymm → ∀ t : K,
      affineEval F (U₀ + t • H) =
        0 + ((G0 * H).trace + c₄ * H 3 3) * t + (c₄ * q2 H) * t ^ 2
          + (c₄ * q3 H) * t ^ 3 + (c₄ * H.det) * t ^ 4 := fun H hH t ↦ by
    rw [affineEval, hF0 (U₀ + t • H) (hU₀.add (hH.smul t))]
    simp only [U₀, q2, q3, G0_trace_mul, det_fin_four, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue]
    ring
  have hd1_U₀ : ∀ H : Mat4 K, H.IsSymm →
      deriv1 (affineEval F) U₀ H = (G0 * H).trace + c₄ * H 3 3 := fun H hH ↦
    deriv1_eq_of_poly4 (hpoly_U₀ H hH)
  have hd2_U₀ : ∀ A B : Mat4 K, A.IsSymm → B.IsSymm →
      deriv2 (affineEval F) U₀ A B = c₄ * (q2 (A + B) - q2 A - q2 B) := fun A B hA hB ↦ by
    simp only [deriv2, deriv2Diag_eq_of_poly4 (hpoly_U₀ (A + B) (hA.add hB)),
      deriv2Diag_eq_of_poly4 (hpoly_U₀ A hA), deriv2Diag_eq_of_poly4 (hpoly_U₀ B hB)]
    ring
  have hd3_U₀ : ∀ A B C : Mat4 K, A.IsSymm → B.IsSymm → C.IsSymm →
      deriv3 (affineEval F) U₀ A B C =
        c₄ * (q3 (A + B + C) - q3 (A + B) - q3 (A + C) - q3 (B + C) + q3 A + q3 B + q3 C) :=
    fun A B C hA hB hC ↦ by
      simp only [deriv3,
        deriv3Diag_eq_of_poly4 (hpoly_U₀ (A + B + C) ((hA.add hB).add hC)),
        deriv3Diag_eq_of_poly4 (hpoly_U₀ (A + B) (hA.add hB)),
        deriv3Diag_eq_of_poly4 (hpoly_U₀ (A + C) (hA.add hC)),
        deriv3Diag_eq_of_poly4 (hpoly_U₀ (B + C) (hB.add hC)),
        deriv3Diag_eq_of_poly4 (hpoly_U₀ A hA),
        deriv3Diag_eq_of_poly4 (hpoly_U₀ B hB),
        deriv3Diag_eq_of_poly4 (hpoly_U₀ C hC)]
      ring
  have hsymU₀ : symbolMat (affineEval F) U₀ =
      !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, c₄] := by
    ext i j
    simp only [symbolMat, Matrix.of_apply, hd1_U₀ (symBasis i j) (symBasis_isSymm i j)]
    fin_cases i <;> fin_cases j <;>
      simp [symBasis, G0_trace_mul, Matrix.single] <;> ring
  have hdetU₀ : (symbolMat (affineEval F) U₀).det ≠ 0 := by
    rw [hsymU₀]
    have : (!![0, 0, 0, (1 : K); 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, c₄] : Mat4 K).det = 1 := by
      simp [det_fin_four]
    rw [this]; exact one_ne_zero
  have hnd : IsNondegenPoint F (graphFrame U₀) := by
    refine ⟨isLagrangian_graphFrame hU₀, hFU₀, gTranslate (-U₀) hU₀.neg,
      gTranslate_neg_moves_to_baseFrame hU₀, ?_⟩
    rw [gTranslate_neg_inv hU₀, symbolMat_translate F hU₀]
    exact hdetU₀
  have hgtU₀ := hGT.2.2 (graphFrame U₀) hnd (gTranslate (-U₀) hU₀.neg)
    (gTranslate_neg_moves_to_baseFrame hU₀)
  rw [gTranslate_neg_inv hU₀] at hgtU₀
  let x : Vec4 K := ![0, 1, 0, 0]
  let y : Vec4 K := ![0, 0, 1, 0]
  let z : Vec4 K := ![-(c₄ / 2), 0, 0, 1]
  have hgt_val := hgtU₀ x y z
    (by rw [symbolMat_translate F hU₀, hsymU₀]; simp [x, gDot, Fin.sum_univ_four])
    (by rw [symbolMat_translate F hU₀, hsymU₀]; simp [y, gDot, Fin.sum_univ_four])
    (by rw [symbolMat_translate F hU₀, hsymU₀]; simp [z, gDot, Fin.sum_univ_four]; ring)
  simp only [gtPoly, symbolMat_translate F hU₀, deriv2_translate F hU₀, deriv3_translate F hU₀,
    hsymU₀] at hgt_val
  rw [hd2_U₀ (rankOne x) (rankOne y) (rankOne_isSymm x) (rankOne_isSymm y),
    hd2_U₀ (rankOne _) (rankOne z) (rankOne_isSymm _) (rankOne_isSymm z),
    hd2_U₀ (rankOne x) (rankOne z) (rankOne_isSymm x) (rankOne_isSymm z),
    hd2_U₀ (symOuter x z) (rankOne y) (symOuter_isSymm x z) (rankOne_isSymm y),
    hd2_U₀ (rankOne y) (rankOne z) (rankOne_isSymm y) (rankOne_isSymm z),
    hd2_U₀ (rankOne x) (symOuter y z) (rankOne_isSymm x) (symOuter_isSymm y z),
    hd3_U₀ (rankOne x) (rankOne y) (rankOne z) (rankOne_isSymm x) (rankOne_isSymm y)
      (rankOne_isSymm z)] at hgt_val
  have hc4sq : -(c₄ ^ 2 / 2) = 0 := by
    have hev : (-(1 / 2 : K) * (c₄ * (q2 (rankOne x + rankOne y) - q2 (rankOne x) - q2 (rankOne y))) *
          (c₄ * (q2 (rankOne (wVec !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, c₄] x y z) + rankOne z) -
            q2 (rankOne (wVec !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, c₄] x y z)) - q2 (rankOne z)))
        - gDot !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, c₄] x y *
          gDot !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, c₄] x z *
          gDot !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, c₄] y z *
          (c₄ * (q3 (rankOne x + rankOne y + rankOne z) - q3 (rankOne x + rankOne y) -
            q3 (rankOne x + rankOne z) - q3 (rankOne y + rankOne z) +
            q3 (rankOne x) + q3 (rankOne y) + q3 (rankOne z)))
        + gDot !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, c₄] x y *
          gDot !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, c₄] y z *
          (c₄ * (q2 (rankOne x + rankOne z) - q2 (rankOne x) - q2 (rankOne z))) *
          (c₄ * (q2 (symOuter x z + rankOne y) - q2 (symOuter x z) - q2 (rankOne y)))
        + gDot !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, c₄] x y *
          gDot !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, c₄] x z *
          (c₄ * (q2 (rankOne y + rankOne z) - q2 (rankOne y) - q2 (rankOne z))) *
          (c₄ * (q2 (rankOne x + symOuter y z) - q2 (rankOne x) - q2 (symOuter y z)))
        - (1 / 2 : K) * gDot !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, c₄] x y ^ 2 *
          (c₄ * (q2 (rankOne x + rankOne z) - q2 (rankOne x) - q2 (rankOne z))) *
          (c₄ * (q2 (rankOne y + rankOne z) - q2 (rankOne y) - q2 (rankOne z)))) = -(c₄ ^ 2 / 2) := by
      simp only [q2, q3, x, y, z, gDot, wVec, rankOne, symOuter, Fin.sum_univ_four,
        Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue]
      ring
    rw [← hev]; exact hgt_val
  have hc4_zero : c₄ ^ 2 = 0 := by linear_combination -2 * hc4sq
  exact sq_eq_zero_iff.mp hc4_zero

/-- Case `M ≠ 0` of Corollary 6.3: evaluating GT at `U_κ = diag(1, 1, 0, 0)` forces `c₄ = -J(M)`. -/
private theorem cor_6_3_ne_zero {F : Frame4 K → K} (hGT : IsGTIntegrable F)
    {M : BinaryQuartic K} {c₄ : K} (hM : M ≠ 0)
    (hF : ∀ U : Mat4 K, U.IsSymm →
      F (graphFrame U) =
        (G0 * U).trace + halfWeylForm M U - (invI M / 4) * e3G0 U + c₄ * U.det) :
    c₄ = -invJ M := by
  obtain ⟨e', he'⟩ : ∃ e' : Vec2 K, quarticEval M e' ≠ 0 := by
    by_contra hall; push Not at hall
    exact hM (binaryQuartic_eq_zero_of_eval hall)
  let Uκ : Mat4 K := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  have hUκ : Uκ.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Uκ]
  have hFUκ : F (graphFrame Uκ) = 0 := by
    rw [hF Uκ hUκ]
    simp [Uκ, G0_trace_mul, halfWeylForm, e3G0_expand, det_fin_four]
  let m00 := M 0 + M 2
  let m01 := M 1 + M 3
  let m11 := M 2 + M 4
  let Gκ : Mat4 K := !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, m00, m01; 1, 0, m01, m11]
  have hd1_Uκ : ∀ H : Mat4 K, H.IsSymm → deriv1 (affineEval F) Uκ H = (Gκ * H).trace := by
    intro H hH
    have hd1_G0 : deriv1 (fun U ↦ (G0 * U).trace) Uκ H = (G0 * H).trace := by
      simp only [deriv1, Uκ, G0_trace_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue]
      ring
    have hd1_W : deriv1 (halfWeylForm M) Uκ H =
        m00 * H 2 2 + m01 * (H 2 3 + H 3 2) + m11 * H 3 3 := by
      have hs23 : H 3 2 = H 2 3 := congrFun (congrFun hH 2) 3
      simp only [deriv1, Uκ, halfWeylForm, m00, m01, m11, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, hs23]
      ring
    have hd1_e3 : deriv1 (e3G0 (K := K)) Uκ H = 0 := by
      simp only [deriv1, Uκ, e3G0_expand, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue]
      ring
    have hd1_det : deriv1 (Matrix.det : Mat4 K → K) Uκ H = 0 := by
      simp only [deriv1, Uκ, det_fin_four, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue]
      ring
    have hsplit : deriv1 (affineEval F) Uκ H =
        deriv1 (fun U ↦ (G0 * U).trace) Uκ H + deriv1 (halfWeylForm M) Uκ H
          - (invI M / 4) * deriv1 (e3G0 (K := K)) Uκ H
          + c₄ * deriv1 (Matrix.det : Mat4 K → K) Uκ H := by
      simp only [deriv1, affineEval,
        hF (Uκ - (2 : K) • H) (hUκ.sub (hH.smul 2)),
        hF (Uκ - H) (hUκ.sub hH),
        hF (Uκ + H) (hUκ.add hH),
        hF (Uκ + (2 : K) • H) (hUκ.add (hH.smul 2))]
      ring
    rw [hsplit, hd1_G0, hd1_W, hd1_e3, hd1_det]
    simp only [G0, Gκ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    ring
  let qUκ : Mat4 K → K := fun H ↦
    halfWeylForm M H
      - (invI M / 2) * (H 0 2 * H 2 3 - H 0 3 * H 2 2 + H 1 2 * H 3 3 - H 1 3 * H 2 3)
      + c₄ * (H 2 2 * H 3 3 - H 2 3 * H 3 2)
  have hd2Diag_Uκ : ∀ H : Mat4 K, H.IsSymm → deriv2Diag (affineEval F) Uκ H = 2 * qUκ H := by
    intro H hH
    have hs02 : H 2 0 = H 0 2 := congrFun (congrFun hH 0) 2
    have hs03 : H 3 0 = H 0 3 := congrFun (congrFun hH 0) 3
    have hs12 : H 2 1 = H 1 2 := congrFun (congrFun hH 1) 2
    have hs13 : H 3 1 = H 1 3 := congrFun (congrFun hH 1) 3
    have hs23 : H 3 2 = H 2 3 := congrFun (congrFun hH 2) 3
    have hd2_G0 : deriv2Diag (fun U ↦ (G0 * U).trace) Uκ H = 0 := by
      simp only [deriv2Diag, Uκ, G0_trace_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue]
      ring
    have hd2_W : deriv2Diag (halfWeylForm M) Uκ H = 2 * halfWeylForm M H := by
      simp only [deriv2Diag, Uκ, halfWeylForm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue]
      ring
    have hd2_e3 : deriv2Diag (e3G0 (K := K)) Uκ H =
        4 * (H 0 2 * H 2 3 - H 0 3 * H 2 2 + H 1 2 * H 3 3 - H 1 3 * H 2 3) := by
      simp only [deriv2Diag, Uκ, e3G0_expand, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, hs02, hs03, hs12, hs13, hs23]
      ring
    have hd2_det : deriv2Diag (Matrix.det : Mat4 K → K) Uκ H =
        2 * (H 2 2 * H 3 3 - H 2 3 * H 3 2) := by
      simp only [deriv2Diag, Uκ, det_fin_four, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue]
      ring
    have hsplit : deriv2Diag (affineEval F) Uκ H =
        deriv2Diag (fun U ↦ (G0 * U).trace) Uκ H + deriv2Diag (halfWeylForm M) Uκ H
          - (invI M / 4) * deriv2Diag (e3G0 (K := K)) Uκ H
          + c₄ * deriv2Diag (Matrix.det : Mat4 K → K) Uκ H := by
      simp only [deriv2Diag, affineEval,
        hF (Uκ - (2 : K) • H) (hUκ.sub (hH.smul 2)),
        hF (Uκ - H) (hUκ.sub hH),
        hF Uκ hUκ,
        hF (Uκ + H) (hUκ.add hH),
        hF (Uκ + (2 : K) • H) (hUκ.add (hH.smul 2))]
      ring
    rw [hsplit, hd2_G0, hd2_W, hd2_e3, hd2_det]
    simp only [qUκ]; ring
  have hd2_Uκ : ∀ A B : Mat4 K, A.IsSymm → B.IsSymm →
      deriv2 (affineEval F) Uκ A B = qUκ (A + B) - qUκ A - qUκ B := fun A B hA hB ↦ by
    simp only [deriv2, hd2Diag_Uκ (A + B) (hA.add hB), hd2Diag_Uκ A hA, hd2Diag_Uκ B hB]
    ring
  have hsymUκ : symbolMat (affineEval F) Uκ = Gκ := by
    ext i j
    simp only [symbolMat, Matrix.of_apply, hd1_Uκ (symBasis i j) (symBasis_isSymm i j)]
    fin_cases i <;> fin_cases j <;>
      simp [Gκ, symBasis, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.single] <;> ring
  have hdetUκ : (symbolMat (affineEval F) Uκ).det ≠ 0 := by
    rw [hsymUκ]
    have : Gκ.det = 1 := by simp [Gκ, det_fin_four]
    rw [this]; exact one_ne_zero
  have hnd : IsNondegenPoint F (graphFrame Uκ) := by
    refine ⟨isLagrangian_graphFrame hUκ, hFUκ, gTranslate (-Uκ) hUκ.neg,
      gTranslate_neg_moves_to_baseFrame hUκ, ?_⟩
    rw [gTranslate_neg_inv hUκ, symbolMat_translate F hUκ]
    exact hdetUκ
  have hgtUκ := hGT.2.2 (graphFrame Uκ) hnd (gTranslate (-Uκ) hUκ.neg)
    (gTranslate_neg_moves_to_baseFrame hUκ)
  rw [gTranslate_neg_inv hUκ] at hgtUκ
  let x : Vec4 K := ![-(m01 / 2), m00 / 2, 1, 0]
  let y : Vec4 K := ![-(m11 / 2), m01 / 2, 0, 1]
  let z : Vec4 K := ![e' 0, e' 1, 0, 0]
  have hgt_val := hgtUκ x y z
    (by rw [symbolMat_translate F hUκ, hsymUκ]; simp [x, Gκ, gDot, Fin.sum_univ_four]; ring)
    (by rw [symbolMat_translate F hUκ, hsymUκ]; simp [y, Gκ, gDot, Fin.sum_univ_four]; ring)
    (by rw [symbolMat_translate F hUκ, hsymUκ]; simp [z, Gκ, gDot, Fin.sum_univ_four])
  simp only [gtPoly, symbolMat_translate F hUκ, deriv2_translate F hUκ, deriv3_translate F hUκ,
    hsymUκ] at hgt_val
  have ht0 : gDot Gκ x y = 0 := by simp [x, y, Gκ, gDot, Fin.sum_univ_four]; ring
  have hw_eq : wVec Gκ x y z = ![-(e' 0 * (m01 / 2)) - e' 1 * (m11 / 2),
      e' 0 * (m00 / 2) + e' 1 * (m01 / 2), e' 0, e' 1] := by
    ext i; fin_cases i <;> simp [wVec, gDot, Gκ, x, y, z, Fin.sum_univ_four]
  have hhxy : deriv2 (affineEval F) Uκ (rankOne x) (rankOne y) = c₄ + invJ M := by
    rw [hd2_Uκ (rankOne x) (rankOne y) (rankOne_isSymm x) (rankOne_isSymm y)]
    simp only [qUκ, x, y, m00, m01, m11, rankOne, halfWeylForm, invI, invJ, Matrix.add_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    ring
  have hhwz : deriv2 (affineEval F) Uκ (rankOne (wVec Gκ x y z)) (rankOne z) = quarticEval M e' := by
    rw [hd2_Uκ (rankOne (wVec Gκ x y z)) (rankOne z) (rankOne_isSymm _) (rankOne_isSymm z), hw_eq]
    simp only [qUκ, z, m00, m01, m11, rankOne, halfWeylForm, invI, quarticEval, Matrix.add_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    ring
  rw [ht0, hhxy, hhwz] at hgt_val
  have hprod : (c₄ + invJ M) * quarticEval M e' = 0 := by linear_combination -2 * hgt_val
  have hsum0 : c₄ + invJ M = 0 := (mul_eq_zero.mp hprod).resolve_right he'
  exact eq_neg_of_add_eq_zero_left hsum0

/-- **Proposition 6.2 & Corollary 6.3:** Fourth-order prolongation determines `c₄ = -J(M)`. -/
theorem cor_6_3_quartic_part {F : Frame4 K → K} (hGT : IsGTIntegrable F)
    {M : BinaryQuartic K} {c₄ : K}
    (hF : ∀ U : Mat4 K, U.IsSymm →
      F (graphFrame U) =
        (G0 * U).trace + halfWeylForm M U - (invI M / 4) * e3G0 U + c₄ * U.det) :
    c₄ = -invJ M := by
  by_cases hM : M = 0
  · subst hM
    have hF0 : ∀ U : Mat4 K, U.IsSymm → F (graphFrame U) = (G0 * U).trace + c₄ * U.det := by
      intro U hU
      have h := hF U hU
      simp only [halfWeylForm, invI, Pi.zero_apply] at h
      linear_combination h
    rw [cor_6_3_zero hGT hF0]; simp [invJ]
  · exact cor_6_3_ne_zero hGT hM hF

end FourthOrder

/-! ## Theorem 1.1: Universal Prolongation Normal Form -/

section Theorem11

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- **Theorem 1.1 (Universal prolongation normal form):** Every formal Gibbons–Tsarev integrable
4D symplectic Monge–Ampère equation over an algebraically closed field of characteristic zero
is `Sp(8, K)`-equivalent to `universalForm M` for some binary quartic `M`. -/
theorem thm_1_1_prolongation_normal_form {F : Frame4 K → K} (hGT : IsGTIntegrable F) :
    ∃ M : BinaryQuartic K, SpEquiv F (universalForm M) := by
  -- Step 1: Move a nondegenerate point L to L₀
  have ⟨hF, ⟨L, hLlag, hFL, g₀, hg₀, hdet₀⟩, _⟩ := hGT
  let F₁ := spPullback g₀⁻¹ F
  have hF₁pl : IsPluckerForm F₁ := hF.pullback g₀⁻¹
  have hEq1 : SpEquiv F F₁ := spEquiv_spPullback F g₀⁻¹
  have hGT₁ : IsGTIntegrable F₁ := isGTIntegrable_of_spEquiv hF hF₁pl hEq1 hGT
  have hF₁0 : F₁ baseFrame = 0 := by
    obtain ⟨hX, hLeq⟩ := toRows₂_zero_iff_eq_baseFrame_mul (isLagrangian_mul_sp g₀ hLlag) hg₀
    have hinv : g₀⁻¹.val * (g₀.val * L) = L := by
      have : g₀⁻¹.val * g₀.val = 1 := congrArg Subtype.val (inv_mul_cancel g₀)
      rw [← Matrix.mul_assoc, this, Matrix.one_mul]
    have hbase : g₀⁻¹.val * (baseFrame : Frame4 K) = L * (Matrix.toRows₁ (g₀.val * L))⁻¹ := by
      calc g₀⁻¹.val * (baseFrame : Frame4 K)
          = (g₀⁻¹.val * (baseFrame : Frame4 K)) *
              (Matrix.toRows₁ (g₀.val * L) * (Matrix.toRows₁ (g₀.val * L))⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hX, Matrix.mul_one]
        _ = ((g₀⁻¹.val * (baseFrame : Frame4 K)) * Matrix.toRows₁ (g₀.val * L)) *
              (Matrix.toRows₁ (g₀.val * L))⁻¹ := by
            rw [Matrix.mul_assoc (g₀⁻¹.val * (baseFrame : Frame4 K))]
        _ = (g₀⁻¹.val * ((baseFrame : Frame4 K) * Matrix.toRows₁ (g₀.val * L))) *
              (Matrix.toRows₁ (g₀.val * L))⁻¹ := by
            rw [Matrix.mul_assoc g₀⁻¹.val (baseFrame : Frame4 K)]
        _ = (g₀⁻¹.val * (g₀.val * L)) * (Matrix.toRows₁ (g₀.val * L))⁻¹ := by rw [← hLeq]
        _ = L * (Matrix.toRows₁ (g₀.val * L))⁻¹ := by rw [hinv]
    rw [show F₁ baseFrame = F (g₀⁻¹.val * baseFrame) from rfl, hbase, hF.mul_right, hFL, mul_zero]
  -- Step 2: Spinor frame congruence + rescaling to normalize symbol to G₀
  set G₁ := symbolMat (affineEval F₁) 0
  have hG₁sym : G₁.IsSymm := symbolMat_isSymm (affineEval F₁) 0
  obtain ⟨P, hPdet, hPeq⟩ := exists_spinor_frame G₁ hG₁sym hdet₀
  let A : Mat4 K := P⁻¹.transpose
  have hPinv_det : IsUnit P⁻¹.det := by
    have : P.det * P⁻¹.det = 1 := by rw [← Matrix.det_mul, Matrix.mul_nonsing_inv P hPdet, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one this)
  have hAdet : IsUnit A.det := by rw [show A.det = P⁻¹.det from Matrix.det_transpose P⁻¹]; exact hPinv_det
  have hAinv : A⁻¹ = P.transpose := by
    apply Matrix.inv_eq_right_inv
    rw [show A = P⁻¹.transpose from rfl, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv P hPdet,
      Matrix.transpose_one]
  let F₂ : Frame4 K → K := fun L ↦ A.det⁻¹ * spPullback (gCongr A hAdet) F₁ L
  have hF₂pl : IsPluckerForm F₂ := (hF₁pl.pullback (gCongr A hAdet)).smul A.det⁻¹
  have hEq2 : SpEquiv F₁ F₂ :=
    (spEquiv_spPullback F₁ (gCongr A hAdet)).trans
      (spEquiv_scale _ (inv_ne_zero hAdet.ne_zero))
  have hGT₂ : IsGTIntegrable F₂ := isGTIntegrable_of_spEquiv hF₁pl hF₂pl hEq2 hGT₁
  have hF₂0 : F₂ baseFrame = 0 := by
    simp only [F₂, baseFrame, spPullback_gCongr_graphFrame hF₁pl A hAdet 0, Matrix.mul_zero,
      Matrix.zero_mul]
    rw [show graphFrame (0 : Mat4 K) = baseFrame from rfl, hF₁0, mul_zero, mul_zero]
  have hsym₂ : symbolMat (affineEval F₂) 0 = G0 := by
    have hscale : ∀ U : Mat4 K, U.IsSymm →
        F₂ (graphFrame U) = A.det⁻¹ * spPullback (gCongr A hAdet) F₁ (graphFrame U) := fun _ _ ↦ rfl
    rw [symbolMat_scale_symm hscale, symbolMat_gCongr hF₁pl A hAdet, smul_smul,
      inv_mul_cancel₀ hAdet.ne_zero, one_smul, hAinv, Matrix.transpose_transpose, hPeq]
  -- Step 3: Shear to eliminate the Ricci part R_S (Lemma 3.4(iii))
  obtain ⟨c₀, c₄₂, G₂, S₂, C₂, M₂, A₂, hG₂, hS₂, hC₂, hdec₂⟩ := hF₂pl.affine_decomp
  have ⟨hc0₂, _, hsym₂', _, _⟩ := affine_decomp_derivs hG₂ hdec₂
  have hc0_eq : c₀ = 0 := by rw [← hc0₂, hF₂0]
  have hG2_eq : G₂ = G0 := by rw [← hsym₂', hsym₂]
  have hdec₂' : ∀ U : Mat4 K, U.IsSymm →
      F₂ (graphFrame U) =
        (G0 * U).trace + halfWeylForm M₂ U + oppHalfWeylForm A₂ U + ricciForm S₂ U
          + (C₂ * U.adjugate).trace + c₄₂ * U.det := fun U hU ↦ by
    rw [hdec₂ U hU, hc0_eq, hG2_eq, zero_add]
  let F₃ := spPullback (gShear (-S₂) hS₂.neg) F₂
  have hF₃pl : IsPluckerForm F₃ := hF₂pl.pullback _
  have hEq3 : SpEquiv F₂ F₃ := spEquiv_spPullback F₂ _
  have hGT₃ : IsGTIntegrable F₃ := isGTIntegrable_of_spEquiv hF₂pl hF₃pl hEq3 hGT₂
  obtain ⟨C₃, c₄₃, hC₃, hdec₃⟩ := shear_kills_ricci hF₂pl hS₂ hdec₂'
  change ∀ U : Mat4 K, U.IsSymm →
      F₃ (graphFrame U) =
        (G0 * U).trace + halfWeylForm M₂ U + oppHalfWeylForm A₂ U
          + (C₃ * U.adjugate).trace + c₄₃ * U.det at hdec₃
  -- Step 4: Half-flatness (Prop 4.1) and chirality alignment via gTau
  have hnd₃ : IsNondegenPoint F₃ baseFrame := by
    have hdec₃0 : ∀ U : Mat4 K, U.IsSymm →
        F₃ (graphFrame U) =
          0 + (G0 * U).trace + halfWeylForm M₂ U + oppHalfWeylForm A₂ U + ricciForm 0 U
            + (C₃ * U.adjugate).trace + c₄₃ * U.det := fun U hU ↦ by
      rw [hdec₃ U hU]; simp [ricciForm]
    have ⟨h0, _, hsym, _, _⟩ := affine_decomp_derivs G0_isSymm hdec₃0
    refine ⟨isLagrangian_graphFrame isSymm_zero, h0, 1, ?_, ?_⟩
    · ext i j; simp [baseFrame, graphFrame, Matrix.toRows₂, Matrix.fromRows_apply_inr]
    · rw [inv_one, spPullback_one, hsym, G0_det]; exact one_ne_zero
  have hgt₃0 : PassesGTAt0 F₃ := by
    have h := hGT₃.2.2 baseFrame hnd₃ 1 (by
      ext i j; simp [baseFrame, graphFrame, Matrix.toRows₂, Matrix.fromRows_apply_inr])
    simpa [spPullback_one] using h
  have hhalf := prop_4_1_half_flat hdec₃ hgt₃0
  obtain ⟨F₄, M, C₄, c₄₄, hF₄pl, hEq4, hC₄, hdec₄⟩ :
      ∃ (F₄ : Frame4 K → K) (M : BinaryQuartic K) (C₄ : Mat4 K) (c₄₄ : K),
        IsPluckerForm F₄ ∧ SpEquiv F₃ F₄ ∧ C₄.IsSymm ∧
        ∀ U : Mat4 K, U.IsSymm →
          F₄ (graphFrame U) =
            (G0 * U).trace + halfWeylForm M U + (C₄ * U.adjugate).trace + c₄₄ * U.det := by
    rcases hhalf with rfl | rfl
    · refine ⟨F₃, M₂, C₃, c₄₃, hF₃pl, SpEquiv.refl F₃, hC₃, fun U hU ↦ ?_⟩
      rw [hdec₃ U hU]; simp [oppHalfWeylForm, halfWeylForm]
    · have hdec₃' : ∀ U : Mat4 K, U.IsSymm →
          F₃ (graphFrame U) =
            (G0 * U).trace + oppHalfWeylForm A₂ U + (C₃ * U.adjugate).trace + c₄₃ * U.det :=
        fun U hU ↦ by rw [hdec₃ U hU]; simp [halfWeylForm]
      obtain ⟨hpl, heq, C', hC', hdec'⟩ := gTau_swap_chiral hF₃pl hC₃ hdec₃'
      exact ⟨fun L ↦ -spPullback gTau F₃ L, A₂, C', c₄₃, hpl, heq, hC', hdec'⟩
  -- Step 5: Cubic determination (Prop 5.2)
  have hGT₄ : IsGTIntegrable F₄ := isGTIntegrable_of_spEquiv hF₃pl hF₄pl hEq4 hGT₃
  have hnd₄ : IsNondegenPoint F₄ baseFrame := by
    have hdec₄0 : ∀ U : Mat4 K, U.IsSymm →
        F₄ (graphFrame U) =
          0 + (G0 * U).trace + halfWeylForm M U + oppHalfWeylForm 0 U + ricciForm 0 U
            + (C₄ * U.adjugate).trace + c₄₄ * U.det := fun U hU ↦ by
      rw [hdec₄ U hU]; simp [oppHalfWeylForm, halfWeylForm, ricciForm]
    have ⟨h0, _, hsym, _, _⟩ := affine_decomp_derivs G0_isSymm hdec₄0
    refine ⟨isLagrangian_graphFrame isSymm_zero, h0, 1, ?_, ?_⟩
    · ext i j; simp [baseFrame, graphFrame, Matrix.toRows₂, Matrix.fromRows_apply_inr]
    · rw [inv_one, spPullback_one, hsym, G0_det]; exact one_ne_zero
  have hgt₄0 : PassesGTAt0 F₄ := by
    have h := hGT₄.2.2 baseFrame hnd₄ 1 (by
      ext i j; simp [baseFrame, graphFrame, Matrix.toRows₂, Matrix.fromRows_apply_inr])
    simpa [spPullback_one] using h
  have hC₄_eq : C₄ = -(invI M / 4) • G0 := prop_5_2_cubic_part hC₄ hdec₄ hgt₄0
  have hdec₄' : ∀ U : Mat4 K, U.IsSymm →
      F₄ (graphFrame U) =
        (G0 * U).trace + halfWeylForm M U - (invI M / 4) * e3G0 U + c₄₄ * U.det := by
    intro U hU
    rw [hdec₄ U hU, hC₄_eq]
    simp only [e3G0, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  -- Step 6: Quartic determination (Prop 6.2 / Cor 6.3)
  have hc₄_eq : c₄₄ = -invJ M := cor_6_3_quartic_part hGT₄ hdec₄'
  -- Step 7: Global Plücker uniqueness on LG(4, 8)
  have heq_glob : ∀ L : Frame4 K, IsLagrangian L → F₄ L = universalForm M L :=
    IsPluckerForm.eq_on_lagrangian_of_eq_on_symm hF₄pl (isPluckerForm_universalForm M) fun U hU ↦ by
      rw [hdec₄' U hU, hc₄_eq, universalForm_graphFrame M hU, universalAffine]
      ring
  have hEq5 : SpEquiv F₄ (universalForm M) :=
    ⟨1, 1, one_ne_zero, fun L hL ↦ by simp [heq_glob L hL]⟩
  exact ⟨M, hEq1.trans (hEq2.trans (hEq3.trans (hEq4.trans hEq5)))⟩

end Theorem11

end Sma4D
