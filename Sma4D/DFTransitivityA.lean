module

public import Sma4D.Defs
public import Sma4D.SymplecticCharts
import Sma4D.GTInvariance
import Sma4D.Prolongation

/-!
# Global `Sp(8, K)`-transitivity on `X^{nd}` for Doubrov–Ferapontov equations (Part A)

Establishes:
- Core transitivity machinery (`IsSpTransitive`, `isSpTransitive_of_spEquiv`,
  `isGTIntegrable_of_isSpTransitive`, `symbolMat_det_ne_zero_in_chart`,
  `isNondegenPoint_graphFrame`),
- `IsPluckerForm` for all six Doubrov–Ferapontov equations,
- Elementary global `Sp(8, K)`-transitivity on `X_F^{nd}` for:
  1. `dfGeneralHeavenly α β` (`α β (α + β) ≠ 0`),
  2. `dfWave`,
  3. `dfFirstHeavenly`,
  4. `dfSecondHeavenly`.
-/

@[expose] public section

namespace Sma4D

open Matrix
open scoped BigOperators

/-! ## Core transitivity and chart lemmas -/

section TransitivityCore

variable {K : Type*} [Field K]

/-- Global transitivity of `Stab_{Sp(8, K)}(X_F)` on the nondegenerate locus `X_F^{nd} ⊂ LG(4, 8)`. -/
def IsSpTransitive (F : Frame4 K → K) : Prop :=
  ∀ L₁ L₂ : Frame4 K, IsNondegenPoint F L₁ → IsNondegenPoint F L₂ →
    ∃ h : symplecticGroup (Fin 4) K, InSpStab F h ∧
      ∃ A : Mat4 K, IsUnit A.det ∧ h.val * L₁ = L₂ * A

theorem InSpStab.one (F : Frame4 K → K) : InSpStab F 1 :=
  ⟨1, one_ne_zero, fun L _ ↦ by simp⟩

theorem InSpStab.inv {F : Frame4 K → K} {h : symplecticGroup (Fin 4) K}
    (hh : InSpStab F h) : InSpStab F h⁻¹ := by
  rcases hh with ⟨c, hc, hrel⟩
  refine ⟨c⁻¹, inv_ne_zero hc, fun L hL ↦ ?_⟩
  have h1 := hrel (h⁻¹.val * L) (isLagrangian_mul_sp h⁻¹ hL)
  have hmul : h.val * (h⁻¹.val * L) = L := by
    have : h.val * h⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel h)
    rw [← Matrix.mul_assoc, this, Matrix.one_mul]
  rw [hmul] at h1
  have := congrArg (c⁻¹ * ·) h1
  simpa [← mul_assoc, inv_mul_cancel₀ hc] using this.symm

theorem InSpStab.mul {F : Frame4 K → K} {h₁ h₂ : symplecticGroup (Fin 4) K}
    (h1 : InSpStab F h₁) (h2 : InSpStab F h₂) : InSpStab F (h₁ * h₂) := by
  rcases h1 with ⟨c₁, hc₁, hr₁⟩
  rcases h2 with ⟨c₂, hc₂, hr₂⟩
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, fun L hL ↦ ?_⟩
  have hmul : (h₁ * h₂).val * L = h₁.val * (h₂.val * L) := by simp [Matrix.mul_assoc]
  rw [hmul, hr₁ (h₂.val * L) (isLagrangian_mul_sp h₂ hL), hr₂ L hL, mul_assoc]

/-- If every `L ∈ X_F^{nd}` can be moved by `Stab(F)` to a single reference point `L₀`,
then `Stab(F)` acts transitively on all of `X_F^{nd}`. -/
theorem isSpTransitive_of_basepoint {F : Frame4 K → K} (L₀ : Frame4 K)
    (hmove : ∀ L : Frame4 K, IsNondegenPoint F L →
      ∃ h : symplecticGroup (Fin 4) K, InSpStab F h ∧
        ∃ A : Mat4 K, IsUnit A.det ∧ h.val * L = L₀ * A) :
    IsSpTransitive F := by
  intro L₁ L₂ hL₁ hL₂
  obtain ⟨h₁, hh₁, A₁, hA₁, heq₁⟩ := hmove L₁ hL₁
  obtain ⟨h₂, hh₂, A₂, hA₂, heq₂⟩ := hmove L₂ hL₂
  refine ⟨h₂⁻¹ * h₁, hh₂.inv.mul hh₁, A₂⁻¹ * A₁, ?_, ?_⟩
  · rw [Matrix.det_mul]
    have hA₂inv : IsUnit A₂⁻¹.det := by
      have : A₂.det * A₂⁻¹.det = 1 := by
        rw [← Matrix.det_mul, Matrix.mul_nonsing_inv A₂ hA₂, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one this)
    exact hA₂inv.mul hA₁
  · have hmul : (h₂⁻¹ * h₁).val * L₁ = h₂⁻¹.val * (h₁.val * L₁) := by simp [Matrix.mul_assoc]
    have hL₀ : h₂⁻¹.val * L₀ = L₂ * A₂⁻¹ := by
      have hinv : h₂⁻¹.val * h₂.val = 1 := congrArg Subtype.val (inv_mul_cancel h₂)
      calc h₂⁻¹.val * L₀ = h₂⁻¹.val * (L₀ * A₂) * A₂⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv A₂ hA₂, Matrix.mul_one]
        _ = h₂⁻¹.val * (h₂.val * L₂) * A₂⁻¹ := by rw [heq₂]
        _ = (h₂⁻¹.val * h₂.val) * L₂ * A₂⁻¹ := by simp only [Matrix.mul_assoc]
        _ = L₂ * A₂⁻¹ := by rw [hinv, Matrix.one_mul]
    calc (h₂⁻¹ * h₁).val * L₁ = h₂⁻¹.val * (L₀ * A₁) := by rw [hmul, heq₁]
      _ = (h₂⁻¹.val * L₀) * A₁ := by rw [Matrix.mul_assoc]
      _ = L₂ * (A₂⁻¹ * A₁) := by rw [hL₀, Matrix.mul_assoc]

/-- `IsSpTransitive` is preserved under `SpEquiv`. -/
theorem isSpTransitive_of_spEquiv [CharZero K] {F₁ F₂ : Frame4 K → K}
    (heq : SpEquiv F₁ F₂) (htrans : IsSpTransitive F₂) :
    IsSpTransitive F₁ := by
  rcases heq with ⟨g, c, hc, hrel⟩
  have hrel' : ∀ L : Frame4 K, IsLagrangian L → F₂ L = c⁻¹ * spPullback g F₁ L := fun L hL ↦ by
    have := congrArg (c⁻¹ * ·) (hrel L hL).symm
    simpa [spPullback, ← mul_assoc, inv_mul_cancel₀ hc] using this
  have hnd_map : ∀ L : Frame4 K, IsNondegenPoint F₁ L → IsNondegenPoint F₂ (g⁻¹.val * L) := fun L hL ↦ by
    rw [isNondegenPoint_scale (inv_ne_zero hc) hrel', isNondegenPoint_spPullback]
    have hg : g.val * (g⁻¹.val * L) = L := by
      have : g.val * g⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel g)
      rw [← Matrix.mul_assoc, this, Matrix.one_mul]
    rwa [hg]
  intro L₁ L₂ hL₁ hL₂
  obtain ⟨h, ⟨d, hd, hstab⟩, A, hA, hmove⟩ := htrans (g⁻¹.val * L₁) (g⁻¹.val * L₂) (hnd_map L₁ hL₁) (hnd_map L₂ hL₂)
  refine ⟨g * h * g⁻¹, ⟨d, hd, fun L hL ↦ ?_⟩, A, hA, ?_⟩
  · have hmul : (g * h * g⁻¹).val * L = g.val * (h.val * (g⁻¹.val * L)) := by
      simp [Matrix.mul_assoc]
    have hL' := isLagrangian_mul_sp g⁻¹ hL
    have h1 := hrel (h.val * (g⁻¹.val * L)) (isLagrangian_mul_sp h hL')
    have h2 := hstab (g⁻¹.val * L) hL'
    have h3 := hrel (g⁻¹.val * L) hL'
    have hg : g.val * (g⁻¹.val * L) = L := by
      have : g.val * g⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel g)
      rw [← Matrix.mul_assoc, this, Matrix.one_mul]
    rw [hg] at h3
    rw [hmul, h1, h2]; linear_combination -d * h3
  · have hg : g.val * (g⁻¹.val * L₂) = L₂ := by
      have : g.val * g⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel g)
      rw [← Matrix.mul_assoc, this, Matrix.one_mul]
    calc (g * h * g⁻¹).val * L₁ = g.val * (h.val * (g⁻¹.val * L₁)) := by simp [Matrix.mul_assoc]
      _ = g.val * ((g⁻¹.val * L₂) * A) := by rw [hmove]
      _ = (g.val * (g⁻¹.val * L₂)) * A := by rw [← Matrix.mul_assoc]
      _ = L₂ * A := by rw [hg]

/-- Unconditional GT-integrability from `IsSpTransitive` + `PassesGTAt0`. -/
theorem isGTIntegrable_of_isSpTransitive [CharZero K] {F : Frame4 K → K} (hF : IsPluckerForm F)
    (hnd0 : IsNondegenPoint F baseFrame) (hgt0 : PassesGTAt0 F)
    (htrans : IsSpTransitive F) :
    IsGTIntegrable F := by
  refine isGTIntegrable_of_transitive hF hnd0 hgt0 fun L hL ↦ ?_
  obtain ⟨h, hh, A, _, hmove⟩ := htrans L baseFrame hL hnd0
  refine ⟨h, hh, ?_⟩
  rw [hmove, baseFrame, graphFrame, fromRows_mul]
  simp only [Matrix.toRows₂_fromRows, Matrix.zero_mul]

/-- In any symplectic chart `g * L = graphFrame U * A`, a nondegenerate point `L ∈ X_F^{nd}`
satisfies `F_g(U) = 0` and `det(symbolMat F_g U) ≠ 0`, where `F_g = spPullback g⁻¹ F`. -/
theorem symbolMat_det_ne_zero_in_chart [CharZero K] {F : Frame4 K → K} (hF : IsPluckerForm F)
    {L : Frame4 K} (hnd : IsNondegenPoint F L) {g : symplecticGroup (Fin 4) K}
    {U A : Mat4 K} (hU : U.IsSymm) (hA : IsUnit A.det) (hchart : g.val * L = graphFrame U * A) :
    spPullback g⁻¹ F (graphFrame U) = 0 ∧
      (symbolMat (affineEval (spPullback g⁻¹ F)) U).det ≠ 0 := by
  have hF0 : spPullback g⁻¹ F (graphFrame U) = 0 := by
    have hmul : g⁻¹.val * (graphFrame U * A) = L := by
      have hg : g⁻¹.val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
      rw [← hchart, ← Matrix.mul_assoc, hg, Matrix.one_mul]
    have h1 : spPullback g⁻¹ F (graphFrame U * A) = F L := by
      simp only [spPullback, hmul]
    rw [(hF.pullback g⁻¹).mul_right, hnd.2.1] at h1
    exact (mul_eq_zero.mp h1).resolve_left hA.ne_zero
  refine ⟨hF0, ?_⟩
  let g₁ : symplecticGroup (Fin 4) K := gTranslate (-U) hU.neg * g
  have hg₁ : Matrix.toRows₂ (g₁.val * L) = 0 := by
    have h1 : g₁.val * L = (gTranslate (-U) hU.neg).val * (g.val * L) := by simp [g₁, Matrix.mul_assoc]
    rw [h1, hchart, ← Matrix.mul_assoc, gTranslate_mul_graphFrame, add_neg_cancel,
      show graphFrame (0 : Mat4 K) = baseFrame from rfl, baseFrame, graphFrame, fromRows_mul]
    simp only [Matrix.toRows₂_fromRows, Matrix.zero_mul]
  rcases hnd with ⟨hL, hFL, g₀, hg₀, hdet₀⟩
  have hFg₁ : IsPluckerForm (spPullback g₁⁻¹ F) := hF.pullback _
  have hinv₁ : g₁⁻¹ = g⁻¹ * gTranslate U hU := by
    simp only [g₁, _root_.mul_inv_rev]
    rw [gTranslate_neg_inv hU]
  have hFg₁0 : spPullback g₁⁻¹ F baseFrame = 0 := by
    rw [hinv₁, spPullback_mul, spPullback, baseFrame, gTranslate_mul_graphFrame, zero_add]
    exact hF0
  have hfac : spPullback g₀⁻¹ F = spPullback (g₀ * g₁⁻¹)⁻¹ (spPullback g₁⁻¹ F) := by
    rw [← spPullback_mul]; congr 1
    group
  have hk' : Matrix.toRows₂ ((g₀ * g₁⁻¹)⁻¹.val * baseFrame) = 0 := by
    have h2 : Matrix.toRows₂ ((g₁ * g₀⁻¹).val * baseFrame) = 0 := mul_inv_stab_baseFrame hL hg₁ hg₀
    rwa [show (g₀ * g₁⁻¹)⁻¹ = g₁ * g₀⁻¹ by rw [_root_.mul_inv_rev, inv_inv]]
  rw [hfac, stab_baseFrame_preserves_symbol_det hFg₁ hFg₁0 hk'] at hdet₀
  have htr : symbolMat (affineEval (spPullback g₁⁻¹ F)) 0 =
      symbolMat (affineEval (spPullback g⁻¹ F)) U := by
    rw [hinv₁, spPullback_mul, symbolMat_translate (spPullback g⁻¹ F) hU]
  rwa [← htr]

/-- A symmetric matrix `U` with `F (graphFrame U) = 0` and `det(symbolMat F U) ≠ 0` gives
a nondegenerate point `graphFrame U ∈ X_F^{nd}`. -/
theorem isNondegenPoint_graphFrame [CharZero K] {F : Frame4 K → K} {U : Mat4 K} (hU : U.IsSymm)
    (hFU : F (graphFrame U) = 0) (hdet : (symbolMat (affineEval F) U).det ≠ 0) :
    IsNondegenPoint F (graphFrame U) := by
  refine ⟨isLagrangian_graphFrame hU, hFU, gTranslate (-U) hU.neg,
    gTranslate_neg_moves_to_baseFrame hU, ?_⟩
  rw [gTranslate_neg_inv hU, symbolMat_translate F hU]
  exact hdet

/-- Convenience wrapper for `exists_partialLeg_chart` returning `(S, U, A)` explicitly. -/
theorem exists_partialLeg_graphFrame {L : Frame4 K} (hL : IsLagrangian L) :
    ∃ (S : Finset (Fin 4)) (U A : Mat4 K), U.IsSymm ∧ IsUnit A.det ∧
      (gPartialLeg S).val * L = graphFrame U * A ∧ ∀ i ∈ S, ∀ j ∈ S, U i j = 0 := by
  obtain ⟨S, hA, hUSS⟩ := exists_partialLeg_chart hL
  have hLs := isLagrangian_mul_sp (gPartialLeg S) hL
  obtain ⟨hU, heq⟩ := lagrangian_eq_graphFrame_mul hLs hA
  exact ⟨S, _, _, hU, hA, heq, hUSS⟩

/-! ## `IsPluckerForm` for all six Doubrov–Ferapontov equations -/

theorem isPluckerForm_dfWave : IsPluckerForm (dfWave (K := K)) := by
  refine ⟨[(1, ![4, 1, 2, 3]), (-1, ![0, 5, 2, 3]), (-1, ![0, 1, 6, 3]), (-1, ![0, 1, 2, 7])],
    fun L ↦ ?_⟩
  simp [dfWave]; ring

theorem isPluckerForm_dfSecondHeavenly : IsPluckerForm (dfSecondHeavenly (K := K)) := by
  refine ⟨[(1, ![0, 1, 4, 3]), (1, ![0, 1, 2, 5]), (1, ![4, 5, 2, 3])], fun L ↦ ?_⟩
  simp [dfSecondHeavenly]; ring

theorem isPluckerForm_dfModifiedHeavenly : IsPluckerForm (dfModifiedHeavenly (K := K)) := by
  refine ⟨[(1, ![0, 1, 4, 3]), (-1, ![0, 4, 2, 7])], fun L ↦ ?_⟩
  simp [dfModifiedHeavenly]; ring

theorem isPluckerForm_dfFirstHeavenly : IsPluckerForm (dfFirstHeavenly (K := K)) := by
  refine ⟨[(1, ![0, 1, 4, 5]), (-1, ![0, 1, 2, 3])], fun L ↦ ?_⟩
  simp [dfFirstHeavenly]; ring

theorem isPluckerForm_dfHusain : IsPluckerForm (dfHusain (K := K)) := by
  refine ⟨[(1, ![4, 1, 2, 3]), (1, ![0, 5, 2, 3]), (1, ![0, 1, 4, 5])], fun L ↦ ?_⟩
  simp [dfHusain]; ring

theorem isPluckerForm_dfGeneralHeavenly (α β : K) :
    IsPluckerForm (dfGeneralHeavenly α β) := by
  refine ⟨[(α, ![0, 4, 2, 6]), (β, ![0, 1, 4, 5])], fun L ↦ ?_⟩
  simp [dfGeneralHeavenly]

/-! ## Elementary linear-algebra helpers -/

/-- If `X : Mat4 K` is singular, some invertible `P` kills row `0` of `P * X`. -/
theorem exists_gl4_zero_row0 {X : Mat4 K} (hX : X.det = 0) :
    ∃ P : Mat4 K, IsUnit P.det ∧ ∀ j : Fin 4, (P * X) 0 j = 0 := by
  have hninj : ¬ Function.Injective X.transpose.mulVec := fun hinj ↦
    (isUnit_det_of_injective_mulVec hinj).ne_zero (by rw [Matrix.det_transpose]; exact hX)
  have hv : ∃ v : Vec4 K, v ≠ 0 ∧ X.transpose.mulVec v = 0 := by
    by_contra hall; push Not at hall
    apply hninj; intro a b hab
    have hsub : X.transpose.mulVec (a - b) = 0 := by
      rw [Matrix.mulVec_sub, hab, sub_self]
    by_contra hne
    exact hall (a - b) (sub_ne_zero.mpr hne) hsub
  obtain ⟨v, hv0, hXv⟩ := hv
  have hrow : ∀ j : Fin 4, ∑ i : Fin 4, v i * X i j = 0 := fun j ↦ by
    have hj := congrFun hXv j
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hj
  by_cases h0 : v 0 ≠ 0
  · refine ⟨!![v 0, v 1, v 2, v 3; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (by simpa [det_fin_four] using h0)
    · intro j; simpa [Matrix.mul_apply, Fin.sum_univ_four] using hrow j
  · push Not at h0
    by_cases h1 : v 1 ≠ 0
    · refine ⟨!![v 0, v 1, v 2, v 3; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], ?_, ?_⟩
      · exact isUnit_iff_ne_zero.mpr (by simp [det_fin_four, h1])
      · intro j; simpa [Matrix.mul_apply, Fin.sum_univ_four] using hrow j
    · push Not at h1
      by_cases h2 : v 2 ≠ 0
      · refine ⟨!![v 0, v 1, v 2, v 3; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1], ?_, ?_⟩
        · exact isUnit_iff_ne_zero.mpr (by simp [det_fin_four, h2])
        · intro j; simpa [Matrix.mul_apply, Fin.sum_univ_four] using hrow j
      · push Not at h2
        have h3 : v 3 ≠ 0 := fun h3 ↦ hv0 (by ext i; fin_cases i <;> simp [h0, h1, h2, h3])
        refine ⟨!![v 0, v 1, v 2, v 3; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0], ?_, ?_⟩
        · exact isUnit_iff_ne_zero.mpr (by simp [det_fin_four, h3])
        · intro j; simpa [Matrix.mul_apply, Fin.sum_univ_four] using hrow j

/-- Given `(a, b) ≠ (0, 0)`, there exists `P ∈ SL₂(K)` with first row `(a, b)`. -/
theorem exists_sl2_first_row {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ P : Mat2 K, P.det = 1 ∧ P 0 0 = a ∧ P 0 1 = b := by
  by_cases ha : a ≠ 0
  · exact ⟨!![a, b; 0, a⁻¹], by simp [Matrix.det_fin_two, mul_inv_cancel₀ ha], rfl, rfl⟩
  · push Not at ha
    have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
    exact ⟨!![0, b; -b⁻¹, 0], by simp [Matrix.det_fin_two, mul_inv_cancel₀ hb], ha.symm, rfl⟩

/-- If row `0` of `toRows₁ L` is zero and `(gPartialLeg S) * L = graphFrame U * A`,
then `0 ∈ S` and row `0` of `U` is zero. -/
theorem row0_zero_in_partialLeg_chart {L : Frame4 K} {S : Finset (Fin 4)} {U A : Mat4 K}
    (hrow0 : ∀ j : Fin 4, Matrix.toRows₁ L 0 j = 0) (hA : IsUnit A.det)
    (hchart : (gPartialLeg S).val * L = graphFrame U * A) :
    (0 : Fin 4) ∈ S ∧ ∀ j : Fin 4, U 0 j = 0 := by
  have h1 : Matrix.toRows₁ ((gPartialLeg S).val * L) = A := by
    have := congrArg Matrix.toRows₁ hchart
    simpa [graphFrame, fromRows_mul] using this
  have h2 : Matrix.toRows₂ ((gPartialLeg S).val * L) = U * A := by
    have := congrArg Matrix.toRows₂ hchart
    simpa [graphFrame, fromRows_mul] using this
  have hmul_rows : (gPartialLeg S).val * L =
      Matrix.fromRows
        (Matrix.diagonal (fun i : Fin 4 ↦ if i ∈ S then (0 : K) else 1) * Matrix.toRows₁ L +
          Matrix.diagonal (fun i : Fin 4 ↦ if i ∈ S then (1 : K) else 0) * Matrix.toRows₂ L)
        ((-Matrix.diagonal (fun i : Fin 4 ↦ if i ∈ S then (1 : K) else 0)) * Matrix.toRows₁ L +
          Matrix.diagonal (fun i : Fin 4 ↦ if i ∈ S then (0 : K) else 1) * Matrix.toRows₂ L) := by
    change Matrix.fromBlocks
      (Matrix.diagonal fun i : Fin 4 ↦ if i ∈ S then (0 : K) else 1)
      (Matrix.diagonal fun i : Fin 4 ↦ if i ∈ S then (1 : K) else 0)
      (-(Matrix.diagonal fun i : Fin 4 ↦ if i ∈ S then (1 : K) else 0))
      (Matrix.diagonal fun i : Fin 4 ↦ if i ∈ S then (0 : K) else 1) * L = _
    conv_lhs => rw [← fromRows_toRows L]
    exact fromBlocks_mul_fromRows _ _ _ _ _ _
  have h0S : (0 : Fin 4) ∈ S := by
    by_contra hnot
    have hA0 : ∀ j : Fin 4, A 0 j = 0 := fun j ↦ by
      rw [← h1, hmul_rows, Matrix.toRows₁_fromRows]
      simp only [Matrix.add_apply, Matrix.diagonal_mul, hnot, ↓reduceIte, one_mul, zero_mul, add_zero]
      exact hrow0 j
    exact hA.ne_zero (Matrix.det_eq_zero_of_row_eq_zero 0 hA0)
  refine ⟨h0S, fun j ↦ ?_⟩
  have hUA0 : ∀ k : Fin 4, (U * A) 0 k = 0 := fun k ↦ by
    rw [← h2, hmul_rows, Matrix.toRows₂_fromRows]
    simp only [Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply, Matrix.diagonal_mul, h0S,
      ↓reduceIte, one_mul, zero_mul, add_zero, neg_eq_zero]
    exact hrow0 k
  have hU0 : (U * A * A⁻¹) 0 j = 0 := by
    simp only [Matrix.mul_apply, hUA0, zero_mul, Finset.sum_const_zero]
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA] using hU0

/-- Helper: extract `symbolMat` from an explicit polynomial formula `f(U + t H) = ...` on `Sym₄`. -/
theorem symbolMat_eq_of_deriv1 [CharZero K] {f : Mat4 K → K} {U G : Mat4 K}
    (hG : G.IsSymm) (h : ∀ H : Mat4 K, H.IsSymm → deriv1 f U H = (G * H).trace) :
    symbolMat f U = G := by
  have h01 : G 1 0 = G 0 1 := congrFun (congrFun hG 0) 1
  have h02 : G 2 0 = G 0 2 := congrFun (congrFun hG 0) 2
  have h03 : G 3 0 = G 0 3 := congrFun (congrFun hG 0) 3
  have h12 : G 2 1 = G 1 2 := congrFun (congrFun hG 1) 2
  have h13 : G 3 1 = G 1 3 := congrFun (congrFun hG 1) 3
  have h23 : G 3 2 = G 2 3 := congrFun (congrFun hG 2) 3
  ext i j
  simp only [symbolMat, Matrix.of_apply]
  rw [h (symBasis i j) (symBasis_isSymm (K := K) i j)]
  fin_cases i <;> fin_cases j <;>
    (simp [symBasis, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.single, h01, h02, h03, h12, h13, h23]; ring)

end TransitivityCore

/-! ## 1. General heavenly equation: `SL₂(K)⁴` transitivity -/

section GeneralHeavenly

variable {K : Type*} [Field K] [CharZero K]

/-- Every diagonal translation preserves `dfGeneralHeavenly α β` identically on all frames. -/
private theorem gTranslate_diag_mem_stab_df6 (α β : K) (d : Fin 4 → K) :
    InSpStab (dfGeneralHeavenly α β)
      (gTranslate (Matrix.diagonal d) (Matrix.isSymm_diagonal d)) := by
  refine ⟨1, one_ne_zero, fun L _ ↦ ?_⟩
  rw [one_mul]
  have hL : ∀ r : Fin 4 → Fin 8,
      frameMinor r ((gTranslate (Matrix.diagonal d) (Matrix.isSymm_diagonal d)).val * L) =
        (((gTranslate (Matrix.diagonal d) (Matrix.isSymm_diagonal d)).val * L).submatrix
          (fun i ↦ rowIdx (r i)) id).det := fun _ ↦ rfl
  simp only [dfGeneralHeavenly, frameMinor]
  have h1 : (((gTranslate (Matrix.diagonal d) (Matrix.isSymm_diagonal d)).val * L).submatrix
      (fun i ↦ rowIdx (![0, 4, 2, 6] i)) id).det =
      (L.submatrix (fun i ↦ rowIdx (![0, 4, 2, 6] i)) id).det := by
    have hmul : ((gTranslate (Matrix.diagonal d) (Matrix.isSymm_diagonal d)).val * L).submatrix
        (fun i ↦ rowIdx (![0, 4, 2, 6] i)) id =
        !![1, 0, 0, 0; d 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, d 2, 1] *
          L.submatrix (fun i ↦ rowIdx (![0, 4, 2, 6] i)) id := by
      ext i j; fin_cases i <;>
        simp [gTranslate, rowIdx, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four,
          Matrix.diagonal]
    rw [hmul, Matrix.det_mul]; simp [det_fin_four]
  have h2 : (((gTranslate (Matrix.diagonal d) (Matrix.isSymm_diagonal d)).val * L).submatrix
      (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id).det =
      (L.submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id).det := by
    have hmul : ((gTranslate (Matrix.diagonal d) (Matrix.isSymm_diagonal d)).val * L).submatrix
        (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id =
        !![1, 0, 0, 0; 0, 1, 0, 0; d 0, 0, 1, 0; 0, d 1, 0, 1] *
          L.submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id := by
      ext i j; fin_cases i <;>
        simp [gTranslate, rowIdx, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four,
          Matrix.diagonal]
    rw [hmul, Matrix.det_mul]; simp [det_fin_four]
  rw [h1, h2]

/-- Every diagonal shear preserves `dfGeneralHeavenly α β` identically on all frames. -/
private theorem gShear_diag_mem_stab_df6 (α β : K) (d : Fin 4 → K) :
    InSpStab (dfGeneralHeavenly α β)
      (gShear (Matrix.diagonal d) (Matrix.isSymm_diagonal d)) := by
  refine ⟨1, one_ne_zero, fun L _ ↦ ?_⟩
  rw [one_mul]
  simp only [dfGeneralHeavenly, frameMinor]
  have h1 : (((gShear (Matrix.diagonal d) (Matrix.isSymm_diagonal d)).val * L).submatrix
      (fun i ↦ rowIdx (![0, 4, 2, 6] i)) id).det =
      (L.submatrix (fun i ↦ rowIdx (![0, 4, 2, 6] i)) id).det := by
    have hmul : ((gShear (Matrix.diagonal d) (Matrix.isSymm_diagonal d)).val * L).submatrix
        (fun i ↦ rowIdx (![0, 4, 2, 6] i)) id =
        !![1, d 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, d 2; 0, 0, 0, 1] *
          L.submatrix (fun i ↦ rowIdx (![0, 4, 2, 6] i)) id := by
      ext i j; fin_cases i <;>
        simp [gShear, rowIdx, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four,
          Matrix.diagonal]
    rw [hmul, Matrix.det_mul]; simp [det_fin_four]
  have h2 : (((gShear (Matrix.diagonal d) (Matrix.isSymm_diagonal d)).val * L).submatrix
      (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id).det =
      (L.submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id).det := by
    have hmul : ((gShear (Matrix.diagonal d) (Matrix.isSymm_diagonal d)).val * L).submatrix
        (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id =
        !![1, 0, d 0, 0; 0, 1, 0, d 1; 0, 0, 1, 0; 0, 0, 0, 1] *
          L.submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id := by
      ext i j; fin_cases i <;>
        simp [gShear, rowIdx, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four,
          Matrix.diagonal]
    rw [hmul, Matrix.det_mul]; simp [det_fin_four]
  rw [h1, h2]

/-- Every partial Legendre transform preserves `dfGeneralHeavenly α β` identically on all frames. -/
private theorem gPartialLeg_mem_stab_df6 (α β : K) (S : Finset (Fin 4)) :
    InSpStab (dfGeneralHeavenly α β) (gPartialLeg S) := by
  refine ⟨1, one_ne_zero, fun L _ ↦ ?_⟩
  rw [one_mul]
  simp only [dfGeneralHeavenly, frameMinor]
  let a0 : K := if (0 : Fin 4) ∈ S then 0 else 1
  let b0 : K := if (0 : Fin 4) ∈ S then 1 else 0
  let a1 : K := if (1 : Fin 4) ∈ S then 0 else 1
  let b1 : K := if (1 : Fin 4) ∈ S then 1 else 0
  let a2 : K := if (2 : Fin 4) ∈ S then 0 else 1
  let b2 : K := if (2 : Fin 4) ∈ S then 1 else 0
  have h1 : (((gPartialLeg S).val * L).submatrix
      (fun i ↦ rowIdx (![0, 4, 2, 6] i)) id).det =
      (L.submatrix (fun i ↦ rowIdx (![0, 4, 2, 6] i)) id).det := by
    have hmul : ((gPartialLeg S).val * L).submatrix (fun i ↦ rowIdx (![0, 4, 2, 6] i)) id =
        !![a0, b0, 0, 0; -b0, a0, 0, 0; 0, 0, a2, b2; 0, 0, -b2, a2] *
          L.submatrix (fun i ↦ rowIdx (![0, 4, 2, 6] i)) id := by
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h2 : (2 : Fin 4) ∈ S <;>
        (ext i j; fin_cases i <;>
          simp [gPartialLeg, rowIdx, a0, b0, a2, b2, h0, h2, Matrix.mul_apply,
            Fintype.sum_sum_type, Fin.sum_univ_four, Matrix.diagonal])
    rw [hmul, Matrix.det_mul]
    have hd : (!![a0, b0, 0, 0; -b0, a0, 0, 0; 0, 0, a2, b2; 0, 0, -b2, a2] : Mat4 K).det = 1 := by
      simp only [det_fin_four, a0, b0, a2, b2]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h2 : (2 : Fin 4) ∈ S <;> simp [h0, h2]
    rw [hd, one_mul]
  have h2 : (((gPartialLeg S).val * L).submatrix
      (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id).det =
      (L.submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id).det := by
    have hmul : ((gPartialLeg S).val * L).submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id =
        !![a0, 0, b0, 0; 0, a1, 0, b1; -b0, 0, a0, 0; 0, -b1, 0, a1] *
          L.submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id := by
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        (ext i j; fin_cases i <;>
          simp [gPartialLeg, rowIdx, a0, b0, a1, b1, h0, h1, Matrix.mul_apply,
            Fintype.sum_sum_type, Fin.sum_univ_four, Matrix.diagonal])
    rw [hmul, Matrix.det_mul]
    have hd : (!![a0, 0, b0, 0; 0, a1, 0, b1; -b0, 0, a0, 0; 0, -b1, 0, a1] : Mat4 K).det = 1 := by
      simp only [det_fin_four, a0, b0, a1, b1]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;> simp [h0, h1]
    rw [hd, one_mul]
  rw [h1, h2]

/-- Every diagonal congruence preserves `dfGeneralHeavenly α β` identically on all frames. -/
private theorem gCongr_diag_mem_stab_df6 (α β : K) (d : Fin 4 → K)
    (hd : IsUnit (Matrix.diagonal d).det) :
    InSpStab (dfGeneralHeavenly α β) (gCongr (Matrix.diagonal d) hd) := by
  have hd_ne : ∀ i : Fin 4, d i ≠ 0 := fun i hi ↦ by
    have : (Matrix.diagonal d).det = 0 := by
      rw [Matrix.det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    exact hd.ne_zero this
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases h : i = j
    · subst h; simp [Matrix.diagonal, mul_inv_cancel₀ (hd_ne i)]
    · simp [Matrix.diagonal, h]
  refine ⟨1, one_ne_zero, fun L _ ↦ ?_⟩
  rw [one_mul]
  simp only [dfGeneralHeavenly, frameMinor]
  have hval : (gCongr (Matrix.diagonal d) hd).val =
      Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal (fun i ↦ (d i)⁻¹)) := by
    change Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d)⁻¹.transpose = _
    rw [hinv, Matrix.diagonal_transpose]
  have h1 : (((gCongr (Matrix.diagonal d) hd).val * L).submatrix
      (fun i ↦ rowIdx (![0, 4, 2, 6] i)) id).det =
      (L.submatrix (fun i ↦ rowIdx (![0, 4, 2, 6] i)) id).det := by
    have hmul : ((gCongr (Matrix.diagonal d) hd).val * L).submatrix
        (fun i ↦ rowIdx (![0, 4, 2, 6] i)) id =
        Matrix.diagonal ![d 0, (d 0)⁻¹, d 2, (d 2)⁻¹] *
          L.submatrix (fun i ↦ rowIdx (![0, 4, 2, 6] i)) id := by
      rw [hval]; ext i j; fin_cases i <;>
        simp [rowIdx, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal]
    rw [hmul, Matrix.det_mul, Matrix.det_diagonal]
    have hprod : d 0 * (d 0)⁻¹ * d 2 * (d 2)⁻¹ = 1 := by
      calc d 0 * (d 0)⁻¹ * d 2 * (d 2)⁻¹ = (d 0 * (d 0)⁻¹) * (d 2 * (d 2)⁻¹) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ (hd_ne 0), mul_inv_cancel₀ (hd_ne 2), mul_one]
    simp [Fin.prod_univ_four, hprod]
  have h2 : (((gCongr (Matrix.diagonal d) hd).val * L).submatrix
      (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id).det =
      (L.submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id).det := by
    have hmul : ((gCongr (Matrix.diagonal d) hd).val * L).submatrix
        (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id =
        Matrix.diagonal ![d 0, d 1, (d 0)⁻¹, (d 1)⁻¹] *
          L.submatrix (fun i ↦ rowIdx (![0, 1, 4, 5] i)) id := by
      rw [hval]; ext i j; fin_cases i <;>
        simp [rowIdx, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal]
    rw [hmul, Matrix.det_mul, Matrix.det_diagonal]
    have hprod : d 0 * d 1 * (d 0)⁻¹ * (d 1)⁻¹ = 1 := by
      calc d 0 * d 1 * (d 0)⁻¹ * (d 1)⁻¹ = (d 0 * (d 0)⁻¹) * (d 1 * (d 1)⁻¹) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ (hd_ne 0), mul_inv_cancel₀ (hd_ne 1), mul_one]
    simp [Fin.prod_univ_four, hprod]
  rw [h1, h2]

omit [CharZero K] in
/-- Affine evaluation of `dfGeneralHeavenly α β` on a symmetric matrix `U`. -/
theorem dfGeneralHeavenly_graphFrame (α β : K) {U : Mat4 K} (hU : U.IsSymm) :
    dfGeneralHeavenly α β (graphFrame U) =
      α * U 0 1 * U 2 3 + β * U 0 2 * U 1 3 - (α + β) * U 0 3 * U 1 2 := by
  have h01 : U 1 0 = U 0 1 := congrFun (congrFun hU 0) 1
  have h02 : U 2 0 = U 0 2 := congrFun (congrFun hU 0) 2
  have h12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
  simp [dfGeneralHeavenly, frameMinor, det_fin_four, graphFrame, rowIdx, h01, h02, h12]
  ring

/-- Symbol matrix of `dfGeneralHeavenly α β` at symmetric `U`. -/
private theorem symbolMat_df6 (α β : K) {U : Mat4 K} (hU : U.IsSymm) :
    symbolMat (affineEval (dfGeneralHeavenly α β)) U =
      (1 / 2 : K) • !![0, α * U 2 3, β * U 1 3, -(α + β) * U 1 2;
                        α * U 2 3, 0, -(α + β) * U 0 3, β * U 0 2;
                        β * U 1 3, -(α + β) * U 0 3, 0, α * U 0 1;
                        -(α + β) * U 1 2, β * U 0 2, α * U 0 1, 0] := by
  apply symbolMat_eq_of_deriv1
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro H hH
    have hp : ∀ t : K, affineEval (dfGeneralHeavenly α β) (U + t • H) =
        (α * U 0 1 * U 2 3 + β * U 0 2 * U 1 3 - (α + β) * U 0 3 * U 1 2)
        + (α * (U 0 1 * H 2 3 + H 0 1 * U 2 3) + β * (U 0 2 * H 1 3 + H 0 2 * U 1 3)
            - (α + β) * (U 0 3 * H 1 2 + H 0 3 * U 1 2)) * t
        + (α * H 0 1 * H 2 3 + β * H 0 2 * H 1 3 - (α + β) * H 0 3 * H 1 2) * t ^ 2
        + 0 * t ^ 3 + 0 * t ^ 4 := fun t ↦ by
      rw [affineEval, dfGeneralHeavenly_graphFrame α β (hU.add (hH.smul t))]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [deriv1_eq_of_poly4 hp]
    have hh01 : H 1 0 = H 0 1 := congrFun (congrFun hH 0) 1
    have hh02 : H 2 0 = H 0 2 := congrFun (congrFun hH 0) 2
    have hh03 : H 3 0 = H 0 3 := congrFun (congrFun hH 0) 3
    have hh12 : H 2 1 = H 1 2 := congrFun (congrFun hH 1) 2
    have hh13 : H 3 1 = H 1 3 := congrFun (congrFun hH 1) 3
    have hh23 : H 3 2 = H 2 3 := congrFun (congrFun hH 2) 3
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_four, hh01, hh02, hh03, hh12, hh13, hh23]
    norm_num; ring

/-- Reference symmetric matrix `P₆(α, β)` for the general heavenly equation. -/
def df6RefMat (α β : K) : Mat4 K :=
  !![0, β, -α, 0; β, 0, 0, 1; -α, 0, 0, 1; 0, 1, 1, 0]

omit [CharZero K] in
theorem df6RefMat_isSymm (α β : K) : (df6RefMat α β).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [df6RefMat]

/-- Helper: applying a rank-1 diagonal shear `gShear (diag(s e_k))` to a symmetric matrix `U`
with `U k k = 0`. -/
private theorem gShear_diag_single_graphFrame {U : Mat4 K} (hU : U.IsSymm) (k : Fin 4) (s : K)
    (hUkk : U k k = 0) :
    let S_mat := Matrix.diagonal (fun i : Fin 4 ↦ if i = k then s else 0)
    let B_mat := (1 : Mat4 K) + S_mat * U
    let U' := Matrix.of fun i j ↦ U i j - s * U i k * U k j
    IsUnit B_mat.det ∧ U'.IsSymm ∧
      (gShear S_mat (Matrix.isSymm_diagonal _)).val * graphFrame U = graphFrame U' * B_mat := by
  intro S_mat B_mat U'
  have hB_det : B_mat.det = 1 := by
    fin_cases k <;> (dsimp at hUkk; simp [B_mat, S_mat, det_fin_four, Matrix.diagonal_mul, hUkk])
  have hU'_sym : U'.IsSymm := by
    ext i j
    have hij : U j i = U i j := congrFun (congrFun hU i) j
    have hik : U k i = U i k := congrFun (congrFun hU i) k
    have hjk : U k j = U j k := congrFun (congrFun hU j) k
    simp only [U', Matrix.transpose_apply, Matrix.of_apply, hij, hik, hjk]; ring
  have hU'_mul : U' * B_mat = U := by
    ext i j
    simp only [Matrix.mul_apply, B_mat, S_mat, U', Matrix.add_apply, Matrix.one_apply,
      Matrix.of_apply, Fin.sum_univ_four]
    fin_cases k <;> (dsimp at hUkk; fin_cases i <;> fin_cases j <;> simp [hUkk] <;> ring)
  refine ⟨isUnit_iff_ne_zero.mpr (by rw [hB_det]; exact one_ne_zero), hU'_sym, ?_⟩
  rw [gShear_mul_graphFrame, graphFrame, fromRows_mul, Matrix.one_mul, hU'_mul]

/-- **Transitivity for General Heavenly (6):** `Stab_{Sp(8, K)}(dfGeneralHeavenly α β)` acts
transitively on `X^{nd}` whenever `α β (α + β) ≠ 0`. -/
theorem dfGeneralHeavenly_transitive {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α + β ≠ 0) :
    IsSpTransitive (dfGeneralHeavenly α β) := by
  apply isSpTransitive_of_basepoint (graphFrame (df6RefMat α β))
  intro L hnd
  -- Step 1: move to affine chart `S = ∅` via `gPartialLeg S ∈ Stab`
  obtain ⟨S, U₀, A₀, hU₀, hA₀, hchart₀, _⟩ := exists_partialLeg_graphFrame hnd.1
  have hg₀_stab := gPartialLeg_mem_stab_df6 α β S
  -- Step 2: kill diagonal entries via diagonal `gTranslate`
  let d₁ : Fin 4 → K := fun i ↦ -U₀ i i
  let g₁ := gTranslate (Matrix.diagonal d₁) (Matrix.isSymm_diagonal d₁)
  have hg₁_stab := gTranslate_diag_mem_stab_df6 α β d₁
  let U₁ : Mat4 K := U₀ + Matrix.diagonal d₁
  have hU₁ : U₁.IsSymm := hU₀.add (Matrix.isSymm_diagonal d₁)
  have hU₁_diag : ∀ i : Fin 4, U₁ i i = 0 := fun i ↦ by simp [U₁, d₁]
  have hchart₁ : (g₁ * gPartialLeg S).val * L = graphFrame U₁ * A₀ := by
    calc (g₁ * gPartialLeg S).val * L = g₁.val * ((gPartialLeg S).val * L) := by
          simp [Matrix.mul_assoc]
      _ = (g₁.val * graphFrame U₀) * A₀ := by rw [hchart₀, Matrix.mul_assoc]
      _ = graphFrame U₁ * A₀ := by rw [gTranslate_mul_graphFrame]
  have ⟨hf₁_0, hdet₁⟩ := symbolMat_det_ne_zero_in_chart (isPluckerForm_dfGeneralHeavenly α β)
    hnd hU₁ hA₀ hchart₁
  have hstab_eq : ∀ g : symplecticGroup (Fin 4) K, InSpStab (dfGeneralHeavenly α β) g →
      ∀ U : Mat4 K, U.IsSymm →
        (spPullback g⁻¹ (dfGeneralHeavenly α β) (graphFrame U) = 0 ↔
          dfGeneralHeavenly α β (graphFrame U) = 0) ∧
        ((symbolMat (affineEval (spPullback g⁻¹ (dfGeneralHeavenly α β))) U).det ≠ 0 ↔
          (symbolMat (affineEval (dfGeneralHeavenly α β)) U).det ≠ 0) := by
    intro g hg U hU
    rcases hg.inv with ⟨c, hc, hrel⟩
    have h1 : spPullback g⁻¹ (dfGeneralHeavenly α β) (graphFrame U) =
        c * dfGeneralHeavenly α β (graphFrame U) := hrel (graphFrame U) (isLagrangian_graphFrame hU)
    have h2 : symbolMat (affineEval (spPullback g⁻¹ (dfGeneralHeavenly α β))) U =
        c • symbolMat (affineEval (dfGeneralHeavenly α β)) U := by
      ext i j; simp only [symbolMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, deriv1, affineEval]
      have hsc : ∀ V : Mat4 K, V.IsSymm →
          spPullback g⁻¹ (dfGeneralHeavenly α β) (graphFrame V) =
            c * dfGeneralHeavenly α β (graphFrame V) := fun V hV ↦
        hrel (graphFrame V) (isLagrangian_graphFrame hV)
      have hsym := symBasis_isSymm (K := K) i j
      rw [hsc _ (hU.sub (hsym.smul 2)), hsc _ (hU.sub hsym),
        hsc _ (hU.add hsym), hsc _ (hU.add (hsym.smul 2))]
      ring
    constructor
    · rw [h1]; exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hc, fun h ↦ by rw [h, mul_zero]⟩
    · rw [h2, Matrix.det_smul, Fintype.card_fin]
      exact ⟨fun h ↦ right_ne_zero_of_mul h, fun h ↦ mul_ne_zero (pow_ne_zero 4 hc) h⟩
  have hU₁_f : dfGeneralHeavenly α β (graphFrame U₁) = 0 :=
    ((hstab_eq _ (hg₁_stab.mul hg₀_stab) U₁ hU₁).1).mp hf₁_0
  have hU₁_det : (symbolMat (affineEval (dfGeneralHeavenly α β)) U₁).det ≠ 0 :=
    ((hstab_eq _ (hg₁_stab.mul hg₀_stab) U₁ hU₁).2).mp hdet₁
  have hshear_one := fun (U : Mat4 K) (hU : U.IsSymm) (k : Fin 4) (s : K) (hUkk : U k k = 0) ↦
    gShear_diag_single_graphFrame hU k s hUkk
  -- Step 3: choose `s ∈ {0, 1, 2}` so that after `gShear (diag(s,0,0,0))`, `u13' ≠ 0 ∧ u23' ≠ 0`
  have hex_s : ∃ s : K, U₁ 1 3 - s * U₁ 1 0 * U₁ 0 3 ≠ 0 ∧ U₁ 2 3 - s * U₁ 2 0 * U₁ 0 3 ≠ 0 := by
    have h01 : U₁ 1 0 = U₁ 0 1 := congrFun (congrFun hU₁ 0) 1
    have h02 : U₁ 2 0 = U₁ 0 2 := congrFun (congrFun hU₁ 0) 2
    rw [dfGeneralHeavenly_graphFrame α β hU₁] at hU₁_f
    rw [symbolMat_df6 α β hU₁, Matrix.det_smul, Fintype.card_fin] at hU₁_det
    have hdet_raw : (!![0, α * U₁ 2 3, β * U₁ 1 3, -(α + β) * U₁ 1 2;
                        α * U₁ 2 3, 0, -(α + β) * U₁ 0 3, β * U₁ 0 2;
                        β * U₁ 1 3, -(α + β) * U₁ 0 3, 0, α * U₁ 0 1;
                        -(α + β) * U₁ 1 2, β * U₁ 0 2, α * U₁ 0 1, 0] : Mat4 K).det ≠ 0 :=
      right_ne_zero_of_mul hU₁_det
    have hp1 : U₁ 1 3 ≠ 0 ∨ U₁ 0 1 * U₁ 0 3 ≠ 0 := by
      by_contra h; push Not at h
      rcases h with ⟨h13, hmul⟩
      rcases mul_eq_zero.mp hmul with h01z | h03z
      · have h03_12 : U₁ 0 3 * U₁ 1 2 = 0 := by
          have : (α + β) * (U₁ 0 3 * U₁ 1 2) = 0 := by rw [h13, h01z] at hU₁_f; linear_combination -hU₁_f
          exact (mul_eq_zero.mp this).resolve_left hαβ
        rcases mul_eq_zero.mp h03_12 with h03z | h12z
        · exact hdet_raw (by simp [det_fin_four, h13, h01z, h03z])
        · exact hdet_raw (by simp [det_fin_four, h13, h01z, h12z])
      · have h01_23 : U₁ 0 1 * U₁ 2 3 = 0 := by
          have : α * (U₁ 0 1 * U₁ 2 3) = 0 := by rw [h13, h03z] at hU₁_f; linear_combination hU₁_f
          exact (mul_eq_zero.mp this).resolve_left hα
        rcases mul_eq_zero.mp h01_23 with h01z | h23z
        · exact hdet_raw (by simp [det_fin_four, h13, h01z, h03z])
        · exact hdet_raw (by simp [det_fin_four, h13, h23z, h03z])
    have hp2 : U₁ 2 3 ≠ 0 ∨ U₁ 0 2 * U₁ 0 3 ≠ 0 := by
      by_contra h; push Not at h
      rcases h with ⟨h23, hmul⟩
      rcases mul_eq_zero.mp hmul with h02z | h03z
      · have h03_12 : U₁ 0 3 * U₁ 1 2 = 0 := by
          have : (α + β) * (U₁ 0 3 * U₁ 1 2) = 0 := by rw [h23, h02z] at hU₁_f; linear_combination -hU₁_f
          exact (mul_eq_zero.mp this).resolve_left hαβ
        rcases mul_eq_zero.mp h03_12 with h03z | h12z
        · exact hdet_raw (by simp [det_fin_four, h23, h02z, h03z])
        · exact hdet_raw (by simp [det_fin_four, h23, h02z, h12z])
      · have h02_13 : U₁ 0 2 * U₁ 1 3 = 0 := by
          have : β * (U₁ 0 2 * U₁ 1 3) = 0 := by rw [h23, h03z] at hU₁_f; linear_combination hU₁_f
          exact (mul_eq_zero.mp this).resolve_left hβ
        rcases mul_eq_zero.mp h02_13 with h02z | h13z
        · exact hdet_raw (by simp [det_fin_four, h23, h02z, h03z])
        · exact hdet_raw (by simp [det_fin_four, h23, h13z, h03z])
    rw [h01, h02]
    by_contra hnone; push Not at hnone
    have c0 := hnone 0
    have c1 := hnone 1
    have c2 := hnone 2
    by_cases z0 : U₁ 1 3 - 0 * U₁ 0 1 * U₁ 0 3 = 0
    · by_cases z1 : U₁ 1 3 - 1 * U₁ 0 1 * U₁ 0 3 = 0
      · have h13z : U₁ 1 3 = 0 := by linear_combination z0
        have hm : U₁ 0 1 * U₁ 0 3 = 0 := by linear_combination z0 - z1
        exact hp1.elim (fun h ↦ h h13z) (fun h ↦ h hm)
      · have w1 := c1 z1
        by_cases z2 : U₁ 1 3 - 2 * U₁ 0 1 * U₁ 0 3 = 0
        · have h13z : U₁ 1 3 = 0 := by linear_combination z0
          have hm : 2 * (U₁ 0 1 * U₁ 0 3) = 0 := by linear_combination z0 - z2
          exact hp1.elim (fun h ↦ h h13z) (fun h ↦ h ((mul_eq_zero.mp hm).resolve_left two_ne_zero))
        · have w2 := c2 z2
          have hm : U₁ 0 2 * U₁ 0 3 = 0 := by linear_combination w1 - w2
          have h23z : U₁ 2 3 = 0 := by linear_combination w1 + hm
          exact hp2.elim (fun h ↦ h h23z) (fun h ↦ h hm)
    · have w0 := c0 z0
      by_cases z1 : U₁ 1 3 - 1 * U₁ 0 1 * U₁ 0 3 = 0
      · by_cases z2 : U₁ 1 3 - 2 * U₁ 0 1 * U₁ 0 3 = 0
        · have hm : U₁ 0 1 * U₁ 0 3 = 0 := by linear_combination z1 - z2
          have h13z : U₁ 1 3 = 0 := by linear_combination z1 + hm
          exact hp1.elim (fun h ↦ h h13z) (fun h ↦ h hm)
        · have w2 := c2 z2
          have h23z : U₁ 2 3 = 0 := by linear_combination w0
          have hm : 2 * (U₁ 0 2 * U₁ 0 3) = 0 := by linear_combination w0 - w2
          exact hp2.elim (fun h ↦ h h23z) (fun h ↦ h ((mul_eq_zero.mp hm).resolve_left two_ne_zero))
      · have w1 := c1 z1
        have h23z : U₁ 2 3 = 0 := by linear_combination w0
        have hm : U₁ 0 2 * U₁ 0 3 = 0 := by linear_combination w0 - w1
        exact hp2.elim (fun h ↦ h h23z) (fun h ↦ h hm)
  obtain ⟨s, hs13, hs23⟩ := hex_s
  let d_s : Fin 4 → K := fun i ↦ if i = 0 then s else 0
  let g₂ := gShear (Matrix.diagonal d_s) (Matrix.isSymm_diagonal d_s)
  have hg₂_stab := gShear_diag_mem_stab_df6 α β d_s
  obtain ⟨hB₂, hU₂', hsh₂⟩ := hshear_one U₁ hU₁ 0 s (hU₁_diag 0)
  set U₂' : Mat4 K := Matrix.of fun i j ↦ U₁ i j - s * U₁ i 0 * U₁ 0 j
  set B₂ : Mat4 K := (1 : Mat4 K) + Matrix.diagonal d_s * U₁
  -- Kill diagonal again
  let d₂ : Fin 4 → K := fun i ↦ -U₂' i i
  let g₃ := gTranslate (Matrix.diagonal d₂) (Matrix.isSymm_diagonal d₂)
  have hg₃_stab := gTranslate_diag_mem_stab_df6 α β d₂
  let U₂ : Mat4 K := U₂' + Matrix.diagonal d₂
  have hU₂ : U₂.IsSymm := hU₂'.add (Matrix.isSymm_diagonal d₂)
  have hU₂_diag : ∀ i : Fin 4, U₂ i i = 0 := fun i ↦ by simp [U₂, d₂]
  have hU₂_13 : U₂ 1 3 ≠ 0 := by simpa [U₂, U₂', Matrix.diagonal] using hs13
  have hU₂_23 : U₂ 2 3 ≠ 0 := by simpa [U₂, U₂', Matrix.diagonal] using hs23
  let G₂ := g₃ * g₂ * g₁ * gPartialLeg S
  have hG₂_stab := ((hg₃_stab.mul hg₂_stab).mul hg₁_stab).mul hg₀_stab
  have hchart₂ : G₂.val * L = graphFrame U₂ * (B₂ * A₀) := by
    have hmulG₂ : G₂.val * L = g₃.val * (g₂.val * ((g₁ * gPartialLeg S).val * L)) := by
      change (((g₃.val * g₂.val) * g₁.val) * (gPartialLeg S).val) * L =
        g₃.val * (g₂.val * ((g₁.val * (gPartialLeg S).val) * L))
      simp only [Matrix.mul_assoc]
    rw [hmulG₂, hchart₁]
    calc g₃.val * (g₂.val * (graphFrame U₁ * A₀))
        = g₃.val * ((g₂.val * graphFrame U₁) * A₀) := by rw [Matrix.mul_assoc]
      _ = (g₃.val * graphFrame U₂') * (B₂ * A₀) := by rw [hsh₂]; simp only [Matrix.mul_assoc]
      _ = graphFrame U₂ * (B₂ * A₀) := by rw [gTranslate_mul_graphFrame]
  -- Step 4: kill `u12` via `gShear (diag(0,0,0, u12 / (u13 * u23)))` + kill diagonal
  let t : K := U₂ 1 2 * (U₂ 1 3 * U₂ 2 3)⁻¹
  let d_t : Fin 4 → K := fun i ↦ if i = 3 then t else 0
  let g₄ := gShear (Matrix.diagonal d_t) (Matrix.isSymm_diagonal d_t)
  have hg₄_stab := gShear_diag_mem_stab_df6 α β d_t
  obtain ⟨hB₄, hU₃', hsh₄⟩ := hshear_one U₂ hU₂ 3 t (hU₂_diag 3)
  set U₃' : Mat4 K := Matrix.of fun i j ↦ U₂ i j - t * U₂ i 3 * U₂ 3 j
  set B₄ : Mat4 K := (1 : Mat4 K) + Matrix.diagonal d_t * U₂
  let d₃ : Fin 4 → K := fun i ↦ -U₃' i i
  let g₅ := gTranslate (Matrix.diagonal d₃) (Matrix.isSymm_diagonal d₃)
  have hg₅_stab := gTranslate_diag_mem_stab_df6 α β d₃
  let U₃ : Mat4 K := U₃' + Matrix.diagonal d₃
  have hU₃ : U₃.IsSymm := hU₃'.add (Matrix.isSymm_diagonal d₃)
  have hU₃_diag : ∀ i : Fin 4, U₃ i i = 0 := fun i ↦ by simp [U₃, d₃]
  have hU₃_12 : U₃ 1 2 = 0 := by
    have h32 : U₂ 3 2 = U₂ 2 3 := congrFun (congrFun hU₂ 2) 3
    simp only [U₃, U₃', Matrix.add_apply, Matrix.diagonal_apply_ne d₃ (by decide : (1 : Fin 4) ≠ 2),
      add_zero, Matrix.of_apply, h32, t]
    have hprod : U₂ 1 3 * U₂ 2 3 ≠ 0 := mul_ne_zero hU₂_13 hU₂_23
    field_simp [hprod]; ring
  have hU₃_13 : U₃ 1 3 ≠ 0 := by
    simpa [U₃, U₃', Matrix.diagonal, hU₂_diag 3] using hU₂_13
  have hU₃_23 : U₃ 2 3 ≠ 0 := by
    simpa [U₃, U₃', Matrix.diagonal, hU₂_diag 3] using hU₂_23
  let G₃ := g₅ * g₄ * G₂
  have hG₃_stab := (hg₅_stab.mul hg₄_stab).mul hG₂_stab
  have hchart₃ : G₃.val * L = graphFrame U₃ * (B₄ * (B₂ * A₀)) := by
    have hmulG₃ : G₃.val * L = g₅.val * (g₄.val * (G₂.val * L)) := by
      change ((g₅.val * g₄.val) * G₂.val) * L = g₅.val * (g₄.val * (G₂.val * L))
      simp only [Matrix.mul_assoc]
    calc G₃.val * L = g₅.val * (g₄.val * (G₂.val * L)) := hmulG₃
      _ = g₅.val * ((g₄.val * graphFrame U₂) * (B₂ * A₀)) := by rw [hchart₂, Matrix.mul_assoc]
      _ = (g₅.val * graphFrame U₃') * (B₄ * (B₂ * A₀)) := by rw [hsh₄]; simp only [Matrix.mul_assoc]
      _ = graphFrame U₃ * (B₄ * (B₂ * A₀)) := by rw [gTranslate_mul_graphFrame]
  have hA₃_u : IsUnit (B₄ * (B₂ * A₀)).det := by
    rw [Matrix.det_mul, Matrix.det_mul]; exact hB₄.mul (hB₂.mul hA₀)
  have ⟨hf₃_0, hdet₃⟩ := symbolMat_det_ne_zero_in_chart (isPluckerForm_dfGeneralHeavenly α β)
    hnd hU₃ hA₃_u hchart₃
  have hU₃_f : dfGeneralHeavenly α β (graphFrame U₃) = 0 := ((hstab_eq _ hG₃_stab U₃ hU₃).1).mp hf₃_0
  have hU₃_det : (symbolMat (affineEval (dfGeneralHeavenly α β)) U₃).det ≠ 0 :=
    ((hstab_eq _ hG₃_stab U₃ hU₃).2).mp hdet₃
  rw [dfGeneralHeavenly_graphFrame α β hU₃, hU₃_12, mul_zero, sub_zero] at hU₃_f
  have hU₃_01 : U₃ 0 1 ≠ 0 := by
    intro h01z
    have h02z : U₃ 0 2 = 0 := by
      have : β * U₃ 0 2 * U₃ 1 3 = 0 := by rw [h01z] at hU₃_f; linear_combination hU₃_f
      exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hU₃_13)).resolve_left hβ
    rw [symbolMat_df6 α β hU₃, Matrix.det_smul, Fintype.card_fin] at hU₃_det
    exact right_ne_zero_of_mul hU₃_det (by simp [det_fin_four, hU₃_12, h01z, h02z])
  -- Step 5: kill `u03` via `gShear (diag(0, u03 / (u01 * u13), 0, 0))` + kill diagonal
  let r : K := U₃ 0 3 * (U₃ 0 1 * U₃ 1 3)⁻¹
  let d_r : Fin 4 → K := fun i ↦ if i = 1 then r else 0
  let g₆ := gShear (Matrix.diagonal d_r) (Matrix.isSymm_diagonal d_r)
  have hg₆_stab := gShear_diag_mem_stab_df6 α β d_r
  obtain ⟨hB₆, hU₄', hsh₆⟩ := hshear_one U₃ hU₃ 1 r (hU₃_diag 1)
  set U₄' : Mat4 K := Matrix.of fun i j ↦ U₃ i j - r * U₃ i 1 * U₃ 1 j
  set B₆ : Mat4 K := (1 : Mat4 K) + Matrix.diagonal d_r * U₃
  let d₄ : Fin 4 → K := fun i ↦ -U₄' i i
  let g₇ := gTranslate (Matrix.diagonal d₄) (Matrix.isSymm_diagonal d₄)
  have hg₇_stab := gTranslate_diag_mem_stab_df6 α β d₄
  let U₄ : Mat4 K := U₄' + Matrix.diagonal d₄
  have hU₄ : U₄.IsSymm := hU₄'.add (Matrix.isSymm_diagonal d₄)
  have hU₄_diag : ∀ i : Fin 4, U₄ i i = 0 := fun i ↦ by simp [U₄, d₄]
  have hU₄_12 : U₄ 1 2 = 0 := by
    simp [U₄, U₄', Matrix.diagonal, hU₃_12, hU₃_diag 1]
  have hU₄_03 : U₄ 0 3 = 0 := by
    simp only [U₄, U₄', Matrix.add_apply, Matrix.diagonal_apply_ne d₄ (by decide : (0 : Fin 4) ≠ 3),
      add_zero, Matrix.of_apply, r]
    have hprod : U₃ 0 1 * U₃ 1 3 ≠ 0 := mul_ne_zero hU₃_01 hU₃_13
    field_simp [hprod]; ring
  have hU₄_13 : U₄ 1 3 ≠ 0 := by simpa [U₄, U₄', Matrix.diagonal, hU₃_diag 1] using hU₃_13
  have hU₄_23 : U₄ 2 3 ≠ 0 := by
    have h21 : U₃ 2 1 = U₃ 1 2 := congrFun (congrFun hU₃ 1) 2
    simpa [U₄, U₄', Matrix.diagonal, h21, hU₃_12] using hU₃_23
  have hU₄_01 : U₄ 0 1 ≠ 0 := by simpa [U₄, U₄', Matrix.diagonal, hU₃_diag 1] using hU₃_01
  let G₄ := g₇ * g₆ * G₃
  have hG₄_stab := (hg₇_stab.mul hg₆_stab).mul hG₃_stab
  have hchart₄ : G₄.val * L = graphFrame U₄ * (B₆ * (B₄ * (B₂ * A₀))) := by
    have hmulG₄ : G₄.val * L = g₇.val * (g₆.val * (G₃.val * L)) := by
      change ((g₇.val * g₆.val) * G₃.val) * L = g₇.val * (g₆.val * (G₃.val * L))
      simp only [Matrix.mul_assoc]
    calc G₄.val * L = g₇.val * (g₆.val * (G₃.val * L)) := hmulG₄
      _ = g₇.val * ((g₆.val * graphFrame U₃) * (B₄ * (B₂ * A₀))) := by rw [hchart₃, Matrix.mul_assoc]
      _ = (g₇.val * graphFrame U₄') * (B₆ * (B₄ * (B₂ * A₀))) := by rw [hsh₆]; simp only [Matrix.mul_assoc]
      _ = graphFrame U₄ * (B₆ * (B₄ * (B₂ * A₀))) := by rw [gTranslate_mul_graphFrame]
  have hA₄_u : IsUnit (B₆ * (B₄ * (B₂ * A₀))).det := by
    rw [Matrix.det_mul]; exact hB₆.mul hA₃_u
  have ⟨hf₄_0, _⟩ := symbolMat_det_ne_zero_in_chart (isPluckerForm_dfGeneralHeavenly α β)
    hnd hU₄ hA₄_u hchart₄
  have hU₄_f : α * U₄ 0 1 * U₄ 2 3 + β * U₄ 0 2 * U₄ 1 3 = 0 := by
    have h1 := ((hstab_eq _ hG₄_stab U₄ hU₄).1).mp hf₄_0
    rw [dfGeneralHeavenly_graphFrame α β hU₄, hU₄_12, mul_zero, sub_zero] at h1
    exact h1
  have hU₄_02 : U₄ 0 2 ≠ 0 := by
    intro h02z
    rw [h02z, mul_zero, zero_mul, add_zero] at hU₄_f
    exact mul_ne_zero (mul_ne_zero hα hU₄_01) hU₄_23 hU₄_f
  -- Step 6: diagonal `gCongr` scales `U₄` directly to `df6RefMat α β`!
  let lam : Fin 4 → K := ![U₄ 0 2 * (-α * U₄ 2 3)⁻¹, U₄ 1 3, U₄ 2 3, 1]
  have hlam_ne : ∀ i : Fin 4, lam i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact mul_ne_zero hU₄_02 (inv_ne_zero (mul_ne_zero (neg_ne_zero.mpr hα) hU₄_23))
    · exact hU₄_13
    · exact hU₄_23
    · exact one_ne_zero
  have hD_u : IsUnit (Matrix.diagonal lam).det := by
    rw [Matrix.det_diagonal]; exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hlam_ne i)
  let g₈ := gCongr (Matrix.diagonal lam) hD_u
  have hg₈_stab := gCongr_diag_mem_stab_df6 α β lam hD_u
  have hD_inv : (Matrix.diagonal lam)⁻¹ = Matrix.diagonal (fun i ↦ (lam i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases h : i = j
    · subst h; simp [Matrix.diagonal, mul_inv_cancel₀ (hlam_ne i)]
    · simp [Matrix.diagonal, h]
  have hscale_eq : (Matrix.diagonal lam)⁻¹.transpose * U₄ * (Matrix.diagonal lam)⁻¹ =
      df6RefMat α β := by
    rw [hD_inv, Matrix.diagonal_transpose]
    have h01 : U₄ 1 0 = U₄ 0 1 := congrFun (congrFun hU₄ 0) 1
    have h02 : U₄ 2 0 = U₄ 0 2 := congrFun (congrFun hU₄ 0) 2
    have h03 : U₄ 3 0 = 0 := by
      have : U₄ 3 0 = U₄ 0 3 := congrFun (congrFun hU₄ 0) 3; rw [this, hU₄_03]
    have h12 : U₄ 2 1 = 0 := by
      have : U₄ 2 1 = U₄ 1 2 := congrFun (congrFun hU₄ 1) 2; rw [this, hU₄_12]
    have h13 : U₄ 3 1 = U₄ 1 3 := congrFun (congrFun hU₄ 1) 3
    have h23 : U₄ 3 2 = U₄ 2 3 := congrFun (congrFun hU₄ 2) 3
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, df6RefMat, lam, hU₄_diag,
        hU₄_03, hU₄_12, h01, h02, h03, h12, h13, h23]
    · field_simp [hU₄_02, hU₄_13, hU₄_23, hα]; linear_combination -hU₄_f
    · field_simp [hU₄_02, hU₄_23, hα]
    · field_simp [hU₄_02, hU₄_13, hU₄_23, hα]; linear_combination -hU₄_f
    · field_simp [hU₄_13]
    · field_simp [hU₄_02, hU₄_23, hα]
    · field_simp [hU₄_23]
    · field_simp [hU₄_13]
    · field_simp [hU₄_23]
  refine ⟨g₈ * G₄, hg₈_stab.mul hG₄_stab, Matrix.diagonal lam * (B₆ * (B₄ * (B₂ * A₀))), ?_, ?_⟩
  · rw [Matrix.det_mul]; exact hD_u.mul hA₄_u
  · calc (g₈ * G₄).val * L = g₈.val * (G₄.val * L) := by simp [Matrix.mul_assoc]
      _ = (g₈.val * graphFrame U₄) * (B₆ * (B₄ * (B₂ * A₀))) := by rw [hchart₄, Matrix.mul_assoc]
      _ = graphFrame (df6RefMat α β) * (Matrix.diagonal lam * (B₆ * (B₄ * (B₂ * A₀)))) := by
            rw [gCongr_mul_graphFrame, hscale_eq, Matrix.mul_assoc]

end GeneralHeavenly

/-! ## 2. Linear wave equation (`dfWave`): global transitivity -/

section WaveTransitivity

variable {K : Type*} [Field K] [CharZero K]

/-- Linear Plücker form `F_H(X; Y) = tr(H Y adj(X))` for any symmetric `4 × 4` matrix `H`. -/
def linearPluckerForm (H : Mat4 K) (L : Frame4 K) : K :=
  (H * Matrix.toRows₂ L * (Matrix.toRows₁ L).adjugate).trace

omit [CharZero K] in
/-- Row-replacement determinant identity: `(X.updateRow k v).det = ∑ j, v j * X.adjugate j k`. -/
private theorem det_updateRow_eq_sum_adjugate (X : Mat4 K) (k : Fin 4) (v : Vec4 K) :
    (X.updateRow k v).det = ∑ j : Fin 4, v j * X.adjugate j k := by
  have htr : (X.updateRow k v).transpose = X.transpose.updateCol k v := by
    ext i j; by_cases h : j = k
    · subst h; simp [Matrix.updateRow_self, Matrix.updateCol_self]
    · simp [Matrix.updateRow_ne h, Matrix.updateCol_ne h]
  have h1 : (X.updateRow k v).det = (X.transpose.updateCol k v).det := by
    rw [← Matrix.det_transpose, htr]
  rw [h1]
  have h2 : (X.transpose.updateCol k v).det = X.transpose.cramer v k := rfl
  rw [h2, Matrix.cramer_eq_adjugate_mulVec]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.adjugate_transpose, Matrix.transpose_apply]; ring

omit [CharZero K] in
/-- `dfWave` equals `linearPluckerForm (diag(1, -1, -1, -1))` on ALL `8 × 4` frames `L`. -/
private theorem dfWave_eq_linearPluckerForm (L : Frame4 K) :
    dfWave L = linearPluckerForm (Matrix.diagonal ![1, -1, -1, -1]) L := by
  have hminor : ∀ (k : Fin 4) (r : Fin 4 → Fin 8),
      (∀ i : Fin 4, r i = if i = k then ⟨k.val + 4, by omega⟩ else ⟨i.val, by omega⟩) →
      frameMinor r L = (Matrix.toRows₂ L * (Matrix.toRows₁ L).adjugate) k k := by
    intro k r hr
    have hsub : L.submatrix (fun i ↦ rowIdx (r i)) id =
        (Matrix.toRows₁ L).updateRow k (Matrix.toRows₂ L k) := by
      ext i j; rw [Matrix.submatrix_apply, id_eq, hr i]
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte, Matrix.updateRow_self]
        fin_cases i <;> rfl
      · simp only [hik, ↓reduceIte, Matrix.updateRow_ne hik]
        fin_cases i <;> rfl
    rw [frameMinor, hsub, det_updateRow_eq_sum_adjugate, Matrix.mul_apply]
  have h0 := hminor 0 ![4, 1, 2, 3] (fun i ↦ by fin_cases i <;> rfl)
  have h1 := hminor 1 ![0, 5, 2, 3] (fun i ↦ by fin_cases i <;> rfl)
  have h2 := hminor 2 ![0, 1, 6, 3] (fun i ↦ by fin_cases i <;> rfl)
  have h3 := hminor 3 ![0, 1, 2, 7] (fun i ↦ by fin_cases i <;> rfl)
  rw [dfWave, h0, h1, h2, h3, linearPluckerForm, Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

omit [CharZero K] in
/-- `linearPluckerForm` transforms covariantly under `gCongr P`. -/
private theorem linearPluckerForm_gCongr_inv (H P : Mat4 K) (hP : IsUnit P.det) (L : Frame4 K) :
    spPullback (gCongr P hP)⁻¹ (linearPluckerForm H) L =
      P.det⁻¹ * linearPluckerForm (P * H * P.transpose) L := by
  have hinv_eq : (gCongr P hP)⁻¹.val =
      Matrix.fromBlocks P⁻¹ 0 0 P.transpose := by
    have h1 : (gCongr P hP).val * Matrix.fromBlocks P⁻¹ 0 0 P.transpose = 1 := by
      simp only [gCongr, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, Matrix.mul_nonsing_inv P hP]
      have hT : P⁻¹.transpose * P.transpose = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv P hP, Matrix.transpose_one]
      rw [hT]; exact Matrix.fromBlocks_one
    have h2 : (gCongr P hP)⁻¹.val * (gCongr P hP).val = 1 :=
      congrArg Subtype.val (inv_mul_cancel (gCongr P hP))
    calc (gCongr P hP)⁻¹.val = (gCongr P hP)⁻¹.val * 1 := (Matrix.mul_one _).symm
      _ = (gCongr P hP)⁻¹.val * ((gCongr P hP).val * Matrix.fromBlocks P⁻¹ 0 0 P.transpose) := by
            rw [h1]
      _ = ((gCongr P hP)⁻¹.val * (gCongr P hP).val) * Matrix.fromBlocks P⁻¹ 0 0 P.transpose := by
            rw [Matrix.mul_assoc]
      _ = Matrix.fromBlocks P⁻¹ 0 0 P.transpose := by rw [h2, Matrix.one_mul]
  have hmul : (gCongr P hP)⁻¹.val * L =
      Matrix.fromRows (P⁻¹ * Matrix.toRows₁ L) (P.transpose * Matrix.toRows₂ L) := by
    rw [hinv_eq, ← fromRows_toRows L, fromBlocks_mul_fromRows]
    simp
  have hPinv_det : P⁻¹.det = P.det⁻¹ := by
    have : P.det * P⁻¹.det = 1 := by
      rw [← Matrix.det_mul, Matrix.mul_nonsing_inv P hP, Matrix.det_one]
    exact eq_inv_of_mul_eq_one_right this
  have hadj_Pinv : P⁻¹.adjugate = P.det⁻¹ • P := by
    have h1 := Matrix.mul_adjugate P⁻¹
    rw [hPinv_det] at h1
    have h2 := congrArg (P * ·) h1
    simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one] at h2
    exact h2
  simp only [spPullback, linearPluckerForm, hmul, Matrix.toRows₁_fromRows, Matrix.toRows₂_fromRows]
  rw [Matrix.adjugate_mul_distrib, hadj_Pinv]
  calc (H * (P.transpose * Matrix.toRows₂ L) * ((Matrix.toRows₁ L).adjugate * (P.det⁻¹ • P))).trace
      = (P.det⁻¹ • ((H * P.transpose * Matrix.toRows₂ L * (Matrix.toRows₁ L).adjugate) * P)).trace := by
            simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = P.det⁻¹ * ((H * P.transpose * Matrix.toRows₂ L * (Matrix.toRows₁ L).adjugate) * P).trace := by
            rw [Matrix.trace_smul, smul_eq_mul]
    _ = P.det⁻¹ * (P * (H * P.transpose * Matrix.toRows₂ L * (Matrix.toRows₁ L).adjugate)).trace := by
            rw [Matrix.trace_mul_comm]
    _ = P.det⁻¹ * (P * H * P.transpose * Matrix.toRows₂ L * (Matrix.toRows₁ L).adjugate).trace := by
            simp only [Matrix.mul_assoc]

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

omit [CharZero K] in
/-- Evaluation of `spPullback (gPartialLeg S)⁻¹ (linearPluckerForm H)` on a symmetric matrix `V`
with row `0` zero when `0 ∈ S`. -/
private theorem linearPluckerForm_partialLeg_row0_zero (H : Mat4 K)
    (S : Finset (Fin 4)) (h0S : (0 : Fin 4) ∈ S) {V : Mat4 K} (hV : V.IsSymm)
    (hV0 : ∀ j : Fin 4, V 0 j = 0) :
    let s1 : K := if (1 : Fin 4) ∈ S then 1 else 0
    let s2 : K := if (2 : Fin 4) ∈ S then 1 else 0
    let s3 : K := if (3 : Fin 4) ∈ S then 1 else 0
    spPullback (gPartialLeg S)⁻¹ (linearPluckerForm H) (graphFrame V) =
      H 0 0 * (!![1 - s1 - s1 * V 1 1, -s1 * V 1 2, -s1 * V 1 3;
                  -s2 * V 2 1, 1 - s2 - s2 * V 2 2, -s2 * V 2 3;
                  -s3 * V 3 1, -s3 * V 3 2, 1 - s3 - s3 * V 3 3] : Mat3 K).det := by
  intro s1 s2 s3
  have hinv_leg : (gPartialLeg (K := K) S)⁻¹.val = Matrix.fromBlocks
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
    have h1 : (gPartialLeg (K := K) S).val * Matrix.fromBlocks D (-E) E D = 1 := by
      change Matrix.fromBlocks D E (-E) D * Matrix.fromBlocks D (-E) E D = 1
      simp only [Matrix.fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul, neg_neg, hDE, hED,
        neg_zero, add_zero, hD2E2]
      have : E * E + D * D = 1 := by rw [add_comm, hD2E2]
      rw [this]; exact Matrix.fromBlocks_one
    have h2 : (gPartialLeg (K := K) S)⁻¹.val * (gPartialLeg (K := K) S).val = 1 := by
      change ((gPartialLeg (K := K) S)⁻¹ * gPartialLeg (K := K) S).val = 1
      rw [inv_mul_cancel]; rfl
    calc (gPartialLeg (K := K) S)⁻¹.val = (gPartialLeg (K := K) S)⁻¹.val * 1 := (Matrix.mul_one _).symm
      _ = ((gPartialLeg (K := K) S)⁻¹.val * (gPartialLeg (K := K) S).val) * _ := by rw [← h1, Matrix.mul_assoc]
      _ = _ := by rw [h2, Matrix.one_mul]
  have hV0c : ∀ i : Fin 4, V i 0 = 0 := fun i ↦ by
    have : V i 0 = V 0 i := congrFun (congrFun hV 0) i
    rw [this, hV0 i]
  set X := (!![0, 0, 0, 0;
               0, 1 - s1 - s1 * V 1 1, -s1 * V 1 2, -s1 * V 1 3;
               0, -s2 * V 2 1, 1 - s2 - s2 * V 2 2, -s2 * V 2 3;
               0, -s3 * V 3 1, -s3 * V 3 2, 1 - s3 - s3 * V 3 3] : Mat4 K)
  set Y := (!![1, 0, 0, 0;
               0, s1 + (1 - s1) * V 1 1, (1 - s1) * V 1 2, (1 - s1) * V 1 3;
               0, (1 - s2) * V 2 1, s2 + (1 - s2) * V 2 2, (1 - s2) * V 2 3;
               0, (1 - s3) * V 3 1, (1 - s3) * V 3 2, s3 + (1 - s3) * V 3 3] : Mat4 K)
  have hmul : (gPartialLeg S)⁻¹.val * graphFrame V = Matrix.fromRows X Y := by
    rw [hinv_leg, graphFrame, fromBlocks_mul_fromRows]
    congr 1
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [X, Matrix.diagonal_mul, h0S, hV0, hV0c, s1, s2, s3] <;> split_ifs <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Y, Matrix.diagonal_mul, h0S, hV0, hV0c, s1, s2, s3] <;> split_ifs <;> ring
  have hadj_entry : ∀ i j : Fin 4,
      X.adjugate i j = (X.updateRow j (Pi.single i 1)).det := fun i j ↦ by
    have := det_updateRow_eq_sum_adjugate X j (Pi.single i 1)
    simpa [Fin.sum_univ_four, Pi.single_apply] using this.symm
  set d := (!![1 - s1 - s1 * V 1 1, -s1 * V 1 2, -s1 * V 1 3;
               -s2 * V 2 1, 1 - s2 - s2 * V 2 2, -s2 * V 2 3;
               -s3 * V 3 1, -s3 * V 3 2, 1 - s3 - s3 * V 3 3] : Mat3 K).det
  have hadj : X.adjugate = !![d, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    ext i j
    rw [hadj_entry i j]
    by_cases hj : j = 0
    · subst hj
      by_cases hi : i = 0
      · subst hi
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Fin.isValue]
        have hupd : X.updateRow 0 (Pi.single 0 1) =
            !![1, 0, 0, 0;
               0, 1 - s1 - s1 * V 1 1, -s1 * V 1 2, -s1 * V 1 3;
               0, -s2 * V 2 1, 1 - s2 - s2 * V 2 2, -s2 * V 2 3;
               0, -s3 * V 3 1, -s3 * V 3 2, 1 - s3 - s3 * V 3 3] := by
          ext a b
          by_cases ha : a = 0
          · subst ha; simp [Matrix.updateRow_self, Pi.single_apply]; fin_cases b <;> rfl
          · rw [Matrix.updateRow_ne ha]
            fin_cases a
            · exact absurd rfl ha
            · fin_cases b <;> rfl
            · fin_cases b <;> rfl
            · fin_cases b <;> rfl
        rw [hupd, det_fin_four]
        simp only [d, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; ring
      · have hcol0 : ∀ a : Fin 4, (X.updateRow 0 (Pi.single i 1)) a 0 = 0 := fun a ↦ by
          by_cases ha : a = 0
          · subst ha; simp [Matrix.updateRow_self, Pi.single_eq_of_ne (Ne.symm hi)]
          · rw [Matrix.updateRow_ne ha]
            fin_cases a
            · exact absurd rfl ha
            · rfl
            · rfl
            · rfl
        rw [Matrix.det_eq_zero_of_column_eq_zero 0 hcol0]
        fin_cases i
        · exact absurd rfl hi
        · rfl
        · rfl
        · rfl
    · have hrow0 : ∀ b : Fin 4, (X.updateRow j (Pi.single i 1)) 0 b = 0 := fun b ↦ by
        rw [Matrix.updateRow_ne (Ne.symm hj)]; fin_cases b <;> rfl
      rw [Matrix.det_eq_zero_of_row_eq_zero 0 hrow0]
      fin_cases j
      · exact absurd rfl hj
      · fin_cases i <;> rfl
      · fin_cases i <;> rfl
      · fin_cases i <;> rfl
  simp only [spPullback, linearPluckerForm, hmul, Matrix.toRows₁_fromRows, Matrix.toRows₂_fromRows]
  rw [hadj]
  simp [Y, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]

/-- For ANY symmetric `H`, ANY chart `S` with `0 ∈ S`, and ANY symmetric `U` with row `0` zero,
if `F_H((gPartialLeg S)⁻¹ * graphFrame U) = 0`, then `det(symbolMat) = 0`. -/
private theorem linearPluckerForm_det_symbol_zero_of_row0_zero (H : Mat4 K)
    (S : Finset (Fin 4)) (h0S : (0 : Fin 4) ∈ S) {U : Mat4 K} (hU : U.IsSymm)
    (hU0 : ∀ j : Fin 4, U 0 j = 0)
    (hF0 : spPullback (gPartialLeg S)⁻¹ (linearPluckerForm H) (graphFrame U) = 0) :
    (symbolMat (affineEval (spPullback (gPartialLeg S)⁻¹ (linearPluckerForm H))) U).det = 0 := by
  let s1 : K := if (1 : Fin 4) ∈ S then 1 else 0
  let s2 : K := if (2 : Fin 4) ∈ S then 1 else 0
  let s3 : K := if (3 : Fin 4) ∈ S then 1 else 0
  let d3 : Mat4 K → K := fun V ↦
    (!![1 - s1 - s1 * V 1 1, -s1 * V 1 2, -s1 * V 1 3;
        -s2 * V 2 1, 1 - s2 - s2 * V 2 2, -s2 * V 2 3;
        -s3 * V 3 1, -s3 * V 3 2, 1 - s3 - s3 * V 3 3] : Mat3 K).det
  have hval_zero_row0 : ∀ V : Mat4 K, V.IsSymm → (∀ j : Fin 4, V 0 j = 0) →
      spPullback (gPartialLeg S)⁻¹ (linearPluckerForm H) (graphFrame V) = H 0 0 * d3 V :=
    fun V hV hV0 ↦ linearPluckerForm_partialLeg_row0_zero H S h0S hV hV0
  have hF0' : H 0 0 * d3 U = 0 := by rw [← hval_zero_row0 U hU hU0]; exact hF0
  set G := symbolMat (affineEval (spPullback (gPartialLeg S)⁻¹ (linearPluckerForm H))) U
  have hG_sub : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      G i j = H 0 0 * deriv1 d3 U (symBasis i j) := by
    intro i j hi hj
    have hsym0 : ∀ k : Fin 4, symBasis (K := K) i j 0 k = 0 := fun k ↦ by
      simp [symBasis, Matrix.single, hi, hj]
    have hsym := symBasis_isSymm (K := K) i j
    have hev : ∀ t : K, affineEval (spPullback (gPartialLeg S)⁻¹ (linearPluckerForm H))
        (U + t • symBasis i j) = H 0 0 * d3 (U + t • symBasis i j) := fun t ↦
      hval_zero_row0 (U + t • symBasis i j) (hU.add (hsym.smul t))
        (fun k ↦ by simp [hU0 k, hsym0 k])
    have hev_sub : ∀ t : K, affineEval (spPullback (gPartialLeg S)⁻¹ (linearPluckerForm H))
        (U - t • symBasis i j) = H 0 0 * d3 (U - t • symBasis i j) := fun t ↦ by
      rw [sub_eq_add_neg, ← neg_smul]; exact hev (-t)
    have h1 := hev 1; rw [one_smul] at h1
    have hm1 := hev_sub 1; rw [one_smul] at hm1
    have h2 := hev 2
    have hm2 := hev_sub 2
    simp only [G, symbolMat, Matrix.of_apply, deriv1, h1, hm1, h2, hm2]
    ring
  rcases mul_eq_zero.mp hF0' with hH0 | hd0
  · have hG0 : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → G i j = 0 := fun i j hi hj ↦ by
      rw [hG_sub i j hi hj, hH0, zero_mul]
    apply det_zero_of_minor2_sub123_zero G <;>
      simp [hG0 1 1 (by decide) (by decide), hG0 1 2 (by decide) (by decide),
        hG0 1 3 (by decide) (by decide), hG0 2 1 (by decide) (by decide),
        hG0 2 2 (by decide) (by decide), hG0 2 3 (by decide) (by decide),
        hG0 3 1 (by decide) (by decide), hG0 3 2 (by decide) (by decide),
        hG0 3 3 (by decide) (by decide)]
  · let a1 := 1 - s1; let b1 := -s1
    let a2 := 1 - s2; let b2 := -s2
    let a3 := 1 - s3; let b3 := -s3
    have h12 : U 2 1 = U 1 2 := congrFun (congrFun hU 1) 2
    have h13 : U 3 1 = U 1 3 := congrFun (congrFun hU 1) 3
    have h23 : U 3 2 = U 2 3 := congrFun (congrFun hU 2) 3
    have hd3_eq :
        (a1 + b1 * U 1 1) * ((a2 + b2 * U 2 2) * (a3 + b3 * U 3 3) - b2 * b3 * U 2 3 ^ 2)
        - b1 * b2 * U 1 2 * (U 1 2 * (a3 + b3 * U 3 3) - b3 * U 1 3 * U 2 3)
        + b1 * b3 * U 1 3 * (b2 * U 1 2 * U 2 3 - (a2 + b2 * U 2 2) * U 1 3) = 0 := by
      simp only [d3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, h12, h13, h23] at hd0
      simp only [a1, a2, a3, b1, b2, b3]
      linear_combination hd0
    have hd3_deriv : ∀ H : Mat4 K, H.IsSymm →
        deriv1 d3 U H =
          b1 * ((a2 + b2 * U 2 2) * (a3 + b3 * U 3 3) - b2 * b3 * U 2 3 ^ 2) * H 1 1
        + 2 * (b1 * b2 * (b3 * U 1 3 * U 2 3 - (a3 + b3 * U 3 3) * U 1 2)) * H 1 2
        + 2 * (b1 * b3 * (b2 * U 1 2 * U 2 3 - (a2 + b2 * U 2 2) * U 1 3)) * H 1 3
        + b2 * ((a1 + b1 * U 1 1) * (a3 + b3 * U 3 3) - b1 * b3 * U 1 3 ^ 2) * H 2 2
        + 2 * (b2 * b3 * (b1 * U 1 2 * U 1 3 - (a1 + b1 * U 1 1) * U 2 3)) * H 2 3
        + b3 * ((a1 + b1 * U 1 1) * (a2 + b2 * U 2 2) - b1 * b2 * U 1 2 ^ 2) * H 3 3 := by
      intro H hH
      have hh12 : H 2 1 = H 1 2 := congrFun (congrFun hH 1) 2
      have hh13 : H 3 1 = H 1 3 := congrFun (congrFun hH 1) 3
      have hh23 : H 3 2 = H 2 3 := congrFun (congrFun hH 2) 3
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
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
          h12, h13, h23, hh12, hh13, hh23, a1, a2, a3, b1, b2, b3]
        ring
      exact deriv1_eq_of_poly4 hp
    have hG11 : G 1 1 = H 0 0 * (b1 * ((a2 + b2 * U 2 2) * (a3 + b3 * U 3 3) - b2 * b3 * U 2 3 ^ 2)) := by
      rw [hG_sub 1 1 (by decide) (by decide), hd3_deriv _ (symBasis_isSymm 1 1)]
      congr 1; simp [symBasis, Matrix.single]; ring
    have hG22 : G 2 2 = H 0 0 * (b2 * ((a1 + b1 * U 1 1) * (a3 + b3 * U 3 3) - b1 * b3 * U 1 3 ^ 2)) := by
      rw [hG_sub 2 2 (by decide) (by decide), hd3_deriv _ (symBasis_isSymm 2 2)]
      congr 1; simp [symBasis, Matrix.single]; ring
    have hG33 : G 3 3 = H 0 0 * (b3 * ((a1 + b1 * U 1 1) * (a2 + b2 * U 2 2) - b1 * b2 * U 1 2 ^ 2)) := by
      rw [hG_sub 3 3 (by decide) (by decide), hd3_deriv _ (symBasis_isSymm 3 3)]
      congr 1; simp [symBasis, Matrix.single]; ring
    have hG12 : G 1 2 = H 0 0 * (b1 * b2 * (b3 * U 1 3 * U 2 3 - (a3 + b3 * U 3 3) * U 1 2)) := by
      rw [hG_sub 1 2 (by decide) (by decide), hd3_deriv _ (symBasis_isSymm 1 2)]
      congr 1; simp [symBasis, Matrix.single]; ring
    have hG21 : G 2 1 = G 1 2 := by
      rw [hG_sub 2 1 (by decide) (by decide), hG_sub 1 2 (by decide) (by decide)]
      congr 2; ext a b; simp [symBasis, add_comm]
    have hG13 : G 1 3 = H 0 0 * (b1 * b3 * (b2 * U 1 2 * U 2 3 - (a2 + b2 * U 2 2) * U 1 3)) := by
      rw [hG_sub 1 3 (by decide) (by decide), hd3_deriv _ (symBasis_isSymm 1 3)]
      congr 1; simp [symBasis, Matrix.single]; ring
    have hG31 : G 3 1 = G 1 3 := by
      rw [hG_sub 3 1 (by decide) (by decide), hG_sub 1 3 (by decide) (by decide)]
      congr 2; ext a b; simp [symBasis, add_comm]
    have hG23 : G 2 3 = H 0 0 * (b2 * b3 * (b1 * U 1 2 * U 1 3 - (a1 + b1 * U 1 1) * U 2 3)) := by
      rw [hG_sub 2 3 (by decide) (by decide), hd3_deriv _ (symBasis_isSymm 2 3)]
      congr 1; simp [symBasis, Matrix.single]; ring
    have hG32 : G 3 2 = G 2 3 := by
      rw [hG_sub 3 2 (by decide) (by decide), hG_sub 2 3 (by decide) (by decide)]
      congr 2; ext a b; simp [symBasis, add_comm]
    apply det_zero_of_minor2_sub123_zero G
    · rw [hG21, hG11, hG22, hG12]; linear_combination H 0 0 ^ 2 * b1 * b2 * (a3 + b3 * U 3 3) * hd3_eq
    · rw [hG21, hG11, hG23, hG13, hG12]; linear_combination -(H 0 0 ^ 2 * b1 * b2 * b3 * U 2 3) * hd3_eq
    · rw [hG12, hG23, hG13, hG22]; linear_combination H 0 0 ^ 2 * b1 * b2 * b3 * U 1 3 * hd3_eq
    · rw [hG32, hG31, hG11, hG23, hG12, hG13]; linear_combination -(H 0 0 ^ 2 * b1 * b2 * b3 * U 2 3) * hd3_eq
    · rw [hG31, hG11, hG33, hG13]; linear_combination H 0 0 ^ 2 * b1 * b3 * (a2 + b2 * U 2 2) * hd3_eq
    · rw [hG32, hG12, hG33, hG13, hG23]; linear_combination -(H 0 0 ^ 2 * b1 * b2 * b3 * U 1 2) * hd3_eq
    · rw [hG21, hG32, hG31, hG22, hG12, hG23, hG13]; linear_combination H 0 0 ^ 2 * b1 * b2 * b3 * U 1 3 * hd3_eq
    · rw [hG21, hG31, hG33, hG23, hG12, hG13]; linear_combination -(H 0 0 ^ 2 * b1 * b2 * b3 * U 1 2) * hd3_eq
    · rw [hG32, hG22, hG33, hG23]; linear_combination H 0 0 ^ 2 * b2 * b3 * (a1 + b1 * U 1 1) * hd3_eq

/-- Every nondegenerate point of `dfWave` lies in the affine graph chart (`det X ≠ 0`). -/
private theorem dfWave_det_toRows1_ne_zero {L : Frame4 K} (hnd : IsNondegenPoint dfWave L) :
    (Matrix.toRows₁ L).det ≠ 0 := by
  intro hdet0
  obtain ⟨P, hP, hrow0⟩ := exists_gl4_zero_row0 hdet0
  let L' : Frame4 K := (gCongr P hP).val * L
  have hL'_row0 : ∀ j : Fin 4, Matrix.toRows₁ L' 0 j = 0 := fun j ↦ by
    have hmul : L' = Matrix.fromRows (P * Matrix.toRows₁ L) (P⁻¹.transpose * Matrix.toRows₂ L) := by
      dsimp only [L', gCongr]
      rw [← fromRows_toRows L, fromBlocks_mul_fromRows]
      simp
    rw [hmul, Matrix.toRows₁_fromRows]; exact hrow0 j
  obtain ⟨S, U, A, hU, hA, hchart, _⟩ :=
    exists_partialLeg_graphFrame (isLagrangian_mul_sp (gCongr P hP) hnd.1)
  have ⟨h0S, hU0⟩ := row0_zero_in_partialLeg_chart hL'_row0 hA hchart
  have hchart_L : (gPartialLeg S * gCongr P hP).val * L = graphFrame U * A := by
    simpa [L', Matrix.mul_assoc] using hchart
  have ⟨hF0, hdetG⟩ := symbolMat_det_ne_zero_in_chart isPluckerForm_dfWave hnd hU hA hchart_L
  set D : Mat4 K := Matrix.diagonal ![1, -1, -1, -1]
  have hrel : ∀ M : Frame4 K,
      spPullback (gPartialLeg S * gCongr P hP)⁻¹ dfWave M =
        P.det⁻¹ * spPullback (gPartialLeg S)⁻¹ (linearPluckerForm (P * D * P.transpose)) M := fun M ↦ by
    rw [_root_.mul_inv_rev, spPullback_mul]
    have h1 : ∀ N : Frame4 K, spPullback (gCongr P hP)⁻¹ dfWave N =
        P.det⁻¹ * linearPluckerForm (P * D * P.transpose) N := fun N ↦ by
      have heq : dfWave = linearPluckerForm D := funext dfWave_eq_linearPluckerForm
      rw [heq, linearPluckerForm_gCongr_inv D P hP N]
    exact h1 ((gPartialLeg S)⁻¹.val * M)
  have hF0' : spPullback (gPartialLeg S)⁻¹ (linearPluckerForm (P * D * P.transpose)) (graphFrame U) = 0 := by
    rw [hrel (graphFrame U)] at hF0
    exact (mul_eq_zero.mp hF0).resolve_left (inv_ne_zero hP.ne_zero)
  have hdet0' := linearPluckerForm_det_symbol_zero_of_row0_zero (P * D * P.transpose) S h0S hU hU0 hF0'
  have hsym_eq : symbolMat (affineEval (spPullback (gPartialLeg S * gCongr P hP)⁻¹ dfWave)) U =
      P.det⁻¹ • symbolMat (affineEval (spPullback (gPartialLeg S)⁻¹
        (linearPluckerForm (P * D * P.transpose)))) U := by
    ext i j; simp only [symbolMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, affineEval,
      deriv1, hrel]
    ring
  rw [hsym_eq, Matrix.det_smul, Fintype.card_fin, hdet0', mul_zero] at hdetG
  exact hdetG rfl

/-- **Transitivity for Linear Wave (1):** `Stab_{Sp(8, K)}(dfWave)` acts transitively on `X^{nd}`. -/
theorem dfWave_transitive : IsSpTransitive (dfWave (K := K)) := by
  apply isSpTransitive_of_basepoint baseFrame
  intro L hnd
  have hX : IsUnit (Matrix.toRows₁ L).det := isUnit_iff_ne_zero.mpr (dfWave_det_toRows1_ne_zero hnd)
  obtain ⟨hU, hL⟩ := lagrangian_eq_graphFrame_mul hnd.1 hX
  set U := Matrix.toRows₂ L * (Matrix.toRows₁ L)⁻¹
  have hF_U : dfWave (graphFrame U) = 0 := by
    have h1 := hnd.2.1
    rw [hL, isPluckerForm_dfWave.mul_right] at h1
    exact (mul_eq_zero.mp h1).resolve_left hX.ne_zero
  have htr : U 0 0 - U 1 1 - U 2 2 - U 3 3 = 0 := by
    simp only [dfWave_eq_linearPluckerForm, linearPluckerForm, graphFrame, Matrix.toRows₁_fromRows,
      Matrix.toRows₂_fromRows, Matrix.adjugate_one, Matrix.mul_one, Matrix.trace, Matrix.diag,
      Matrix.diagonal_mul, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue] at hF_U
    linear_combination hF_U
  have hstab : InSpStab dfWave (gTranslate (-U) hU.neg) := by
    refine ⟨1, one_ne_zero, fun M hM ↦ ?_⟩
    rw [one_mul]
    have hpl : IsPluckerForm (spPullback (gTranslate (-U) hU.neg) dfWave) :=
      isPluckerForm_dfWave.pullback _
    refine (IsPluckerForm.eq_on_lagrangian_of_eq_on_symm hpl isPluckerForm_dfWave fun V hV ↦ ?_) M hM
    rw [spPullback, gTranslate_mul_graphFrame]
    simp only [dfWave_eq_linearPluckerForm, linearPluckerForm, graphFrame, Matrix.toRows₁_fromRows,
      Matrix.toRows₂_fromRows, Matrix.adjugate_one, Matrix.mul_one, Matrix.trace, Matrix.diag,
      Matrix.diagonal_mul, Matrix.add_apply, Matrix.neg_apply, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    linear_combination -htr
  refine ⟨gTranslate (-U) hU.neg, hstab, Matrix.toRows₁ L, hX, ?_⟩
  conv_lhs => rw [hL]
  rw [← Matrix.mul_assoc, gTranslate_mul_graphFrame, add_neg_cancel, baseFrame]

end WaveTransitivity

end Sma4D

