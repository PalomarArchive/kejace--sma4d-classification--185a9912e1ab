module

public import Sma4D.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Sma4D.SpinorCalculus
import Sma4D.SymplecticCharts
import Sma4D.Symmetries
import Sma4D.LieDimension

/-!
# Binary quartics, `GL₂(K)`-orbits, Petrov classification, and `S₃` cross-ratio modulus

Over an algebraically closed field `K` of characteristic `0`, this module proves:
- Group action laws for `quarticComp` and equivalence-relation properties of `GL2Equiv`,
- `GL₂(K)`-invariance of `Module.finrank K (lieStabGL2 M)`,
- Complete classification of binary quartics into the six Petrov types
  `O, N, III, D, II, I` (`existsUnique_petrovType`),
- Explicit `GL2Equiv` links from the six Doubrov–Ferapontov quartics to `repQuartic`,
- Exact `S₃` projective permutation equivalence of general heavenly parameters
  (`gl2Equiv_df6Quartic_iff`).
-/

@[expose] public section

namespace Sma4D

open Matrix Polynomial
open scoped BigOperators

section GL2Algebra

variable {K : Type*} [Field K]

/-- The binary quartic arising from the general heavenly equation with parameters `(α, β)`. -/
def df6Quartic (α β : K) : BinaryQuartic K :=
  ![0, 1 / (α + β), 2 * (α - β) / (3 * α * β * (α + β)), -1 / (α * β * (α + β)), 0]

/-- Projective `S₃`-permutation equivalence of triples `(α, β, -(α + β))`. -/
def ParamPermEquiv {R : Type*} [CommRing R] (α₁ β₁ α₂ β₂ : R) : Prop :=
  let t₁ : Fin 3 → R := ![α₁, β₁, -(α₁ + β₁)]
  let t₂ : Fin 3 → R := ![α₂, β₂, -(α₂ + β₂)]
  ∃ c : R, c ≠ 0 ∧ ∃ σ : Equiv.Perm (Fin 3), ∀ i : Fin 3, t₁ i = c * t₂ (σ i)

theorem quarticComp_one (M : BinaryQuartic K) : quarticComp (1 : Mat2 K) M = M := by
  ext i; fin_cases i <;> simp [quarticComp, quarticPolar_expand]

theorem quarticComp_mul (B₁ B₂ : Mat2 K) (M : BinaryQuartic K) :
    quarticComp (B₁ * B₂) M = quarticComp B₂ (quarticComp B₁ M) := by
  ext i; fin_cases i <;>
    simp [quarticComp, quarticPolar_expand, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem quarticEval_quarticComp (B : Mat2 K) (M : BinaryQuartic K) (v : Vec2 K) :
    quarticEval (quarticComp B M) v = quarticEval M (B.mulVec v) := by
  simp [quarticEval, quarticComp, quarticPolar_expand, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

theorem quarticComp_zero (B : Mat2 K) : quarticComp B (0 : BinaryQuartic K) = 0 := by
  ext i; fin_cases i <;> simp [quarticComp, quarticPolar_expand]

theorem GL2Equiv.refl (M : BinaryQuartic K) : GL2Equiv M M :=
  ⟨1, by simp, quarticComp_one M⟩

theorem GL2Equiv.symm {M₁ M₂ : BinaryQuartic K} (h : GL2Equiv M₁ M₂) : GL2Equiv M₂ M₁ := by
  obtain ⟨B, hB, rfl⟩ := h
  have hBinv : IsUnit B⁻¹.det := by
    have h1 : B.det * B⁻¹.det = 1 := by
      rw [← Matrix.det_mul, Matrix.mul_nonsing_inv B hB, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (by rw [h1]; exact one_ne_zero))
  refine ⟨B⁻¹, hBinv, ?_⟩
  rw [← quarticComp_mul, Matrix.mul_nonsing_inv B hB, quarticComp_one]

theorem GL2Equiv.trans {M₁ M₂ M₃ : BinaryQuartic K}
    (h₁₂ : GL2Equiv M₁ M₂) (h₂₃ : GL2Equiv M₂ M₃) : GL2Equiv M₁ M₃ := by
  obtain ⟨B₁, hB₁, rfl⟩ := h₁₂
  obtain ⟨B₂, hB₂, rfl⟩ := h₂₃
  refine ⟨B₁ * B₂, ?_, quarticComp_mul B₁ B₂ M₁⟩
  rw [Matrix.det_mul]; exact hB₁.mul hB₂

theorem gl2Equiv_zero_iff {M₁ M₂ : BinaryQuartic K} (h : GL2Equiv M₁ M₂) :
    M₁ = 0 ↔ M₂ = 0 := by
  constructor
  · rintro rfl; obtain ⟨B, _, rfl⟩ := h; exact quarticComp_zero B
  · rintro rfl; obtain ⟨B, _, hM⟩ := h.symm; rw [← hM]; exact quarticComp_zero B

theorem gl2Equiv_invI_zero_iff {M₁ M₂ : BinaryQuartic K} (h : GL2Equiv M₁ M₂) :
    invI M₁ = 0 ↔ invI M₂ = 0 := by
  obtain ⟨B, hB, rfl⟩ := h
  rw [invI_quarticComp]
  exact ⟨fun h0 ↦ by rw [h0, mul_zero],
    fun h0 ↦ (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 4 hB.ne_zero)⟩

theorem gl2Equiv_disc_zero_iff {M₁ M₂ : BinaryQuartic K} (h : GL2Equiv M₁ M₂) :
    invI M₁ ^ 3 - 27 * invJ M₁ ^ 2 = 0 ↔ invI M₂ ^ 3 - 27 * invJ M₂ ^ 2 = 0 := by
  obtain ⟨B, hB, rfl⟩ := h
  have hdisc : invI (quarticComp B M₁) ^ 3 - 27 * invJ (quarticComp B M₁) ^ 2 =
      B.det ^ 12 * (invI M₁ ^ 3 - 27 * invJ M₁ ^ 2) := by
    rw [invI_quarticComp, invJ_quarticComp]; ring
  rw [hdisc]
  exact ⟨fun h0 ↦ by rw [h0, mul_zero],
    fun h0 ↦ (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 12 hB.ne_zero)⟩

/-- Polynomial equivariance identity for the infinitesimal `gl₂(K)` action under `quarticComp`. -/
private theorem gl2InfAct_adj_conj (B X : Mat2 K) (M : BinaryQuartic K) :
    gl2InfAct (B.adjugate * X * B) (quarticComp B M) =
      B.det • quarticComp B (gl2InfAct X M) := by
  ext i; fin_cases i <;>
    simp [gl2InfAct, quarticComp, quarticPolar_expand, Matrix.adjugate_fin_two,
      Matrix.det_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

theorem mem_lieStabGL2_conj {B : Mat2 K} {M : BinaryQuartic K}
    {X : Mat2 K} (hX : gl2InfAct X M = 0) :
    gl2InfAct (B⁻¹ * X * B) (quarticComp B M) = 0 := by
  have hinv : B⁻¹ = B.det⁻¹ • B.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hmul : B⁻¹ * X * B = B.det⁻¹ • (B.adjugate * X * B) := by
    rw [hinv, Matrix.smul_mul, Matrix.smul_mul]
  have hlin : gl2InfAct (B.det⁻¹ • (B.adjugate * X * B)) (quarticComp B M) =
      B.det⁻¹ • gl2InfAct (B.adjugate * X * B) (quarticComp B M) :=
    (gl2InfActLM (quarticComp B M)).map_smul _ _
  rw [hmul, hlin, gl2InfAct_adj_conj, hX, quarticComp_zero, smul_zero, smul_zero]

/-- Conjugate equivalence `lieStabGL2 M ≃ₗ[K] lieStabGL2 (quarticComp B M)` for `B ∈ GL₂(K)`. -/
noncomputable def lieStabGL2EquivOfGL2 {B : Mat2 K} (hB : IsUnit B.det) (M : BinaryQuartic K) :
    lieStabGL2 M ≃ₗ[K] lieStabGL2 (quarticComp B M) where
  toFun X := ⟨B⁻¹ * X.1 * B, mem_lieStabGL2_conj X.2⟩
  map_add' X Y := by
    apply Subtype.ext; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    apply Subtype.ext; simp
  invFun Y := ⟨B * Y.1 * B⁻¹, by
    have hinv : (B⁻¹)⁻¹ = B := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul B hB)
    have hM : quarticComp B⁻¹ (quarticComp B M) = M := by
      rw [← quarticComp_mul, Matrix.mul_nonsing_inv B hB, quarticComp_one]
    have h0 := mem_lieStabGL2_conj (B := B⁻¹) Y.2
    rw [hinv, hM] at h0
    exact h0⟩
  left_inv X := by
    apply Subtype.ext
    change B * (B⁻¹ * X.1 * B) * B⁻¹ = X.1
    calc B * (B⁻¹ * X.1 * B) * B⁻¹
        = (B * B⁻¹) * X.1 * (B * B⁻¹) := by simp only [Matrix.mul_assoc]
      _ = X.1 := by rw [Matrix.mul_nonsing_inv B hB, Matrix.one_mul, Matrix.mul_one]
  right_inv Y := by
    apply Subtype.ext
    change B⁻¹ * (B * Y.1 * B⁻¹) * B = Y.1
    calc B⁻¹ * (B * Y.1 * B⁻¹) * B
        = (B⁻¹ * B) * Y.1 * (B⁻¹ * B) := by simp only [Matrix.mul_assoc]
      _ = Y.1 := by rw [Matrix.nonsing_inv_mul B hB, Matrix.one_mul, Matrix.mul_one]

theorem finrank_lieStabGL2_of_gl2Equiv {M₁ M₂ : BinaryQuartic K} (h : GL2Equiv M₁ M₂) :
    Module.finrank K (lieStabGL2 M₁) = Module.finrank K (lieStabGL2 M₂) := by
  obtain ⟨B, hB, rfl⟩ := h
  exact (lieStabGL2EquivOfGL2 hB M₁).finrank_eq

theorem invI_repQuartic_O : invI (repQuartic .O (0 : K)) = 0 := by simp [repQuartic, invI]
theorem invI_repQuartic_N : invI (repQuartic .N (0 : K)) = 0 := by simp [repQuartic, invI]
theorem invI_repQuartic_III : invI (repQuartic .III (0 : K)) = 0 := by simp [repQuartic, invI]
theorem invI_repQuartic_D : invI (repQuartic .D (0 : K)) = 3 := by simp [repQuartic, invI]
theorem invI_repQuartic_II : invI (repQuartic .II (0 : K)) = 3 := by simp [repQuartic, invI]
theorem invI_repQuartic_I (μ : K) : invI (repQuartic .I μ) = 1 + 3 * μ ^ 2 := by
  simp [repQuartic, invI]

theorem invJ_repQuartic_D : invJ (repQuartic .D (0 : K)) = -1 := by simp [repQuartic, invJ]
theorem invJ_repQuartic_II : invJ (repQuartic .II (0 : K)) = -1 := by simp [repQuartic, invJ]
theorem invJ_repQuartic_I (μ : K) : invJ (repQuartic .I μ) = μ - μ ^ 3 := by
  simp [repQuartic, invJ]

theorem disc_repQuartic_I (μ : K) :
    invI (repQuartic .I μ) ^ 3 - 27 * invJ (repQuartic .I μ) ^ 2 = (1 - 9 * μ ^ 2) ^ 2 := by
  rw [invI_repQuartic_I, invJ_repQuartic_I]; ring

end GL2Algebra

section PetrovUniqueness

variable {K : Type*} [Field K] [CharZero K]

/-- The six Petrov types are pairwise disjoint under `GL₂(K)`-equivalence. -/
theorem petrovType_unique {M : BinaryQuartic K} {t₁ t₂ : PetrovType}
    (h₁ : HasPetrovType M t₁) (h₂ : HasPetrovType M t₂) : t₁ = t₂ := by
  have hfin : ∀ t, HasPetrovType M t →
      (t = .O → Module.finrank K (lieStabGL2 M) = 4) ∧
      (t = .N → Module.finrank K (lieStabGL2 M) = 2) ∧
      (t = .III → Module.finrank K (lieStabGL2 M) = 1 ∧ invI M = 0) ∧
      (t = .D → Module.finrank K (lieStabGL2 M) = 1 ∧ invI M ≠ 0) ∧
      (t = .II → Module.finrank K (lieStabGL2 M) = 0 ∧ invI M ^ 3 - 27 * invJ M ^ 2 = 0) ∧
      (t = .I → invI M ^ 3 - 27 * invJ M ^ 2 ≠ 0) := by
    intro t ht
    cases t with
    | O =>
      refine ⟨fun _ ↦ ?_, by simp, by simp, by simp, by simp, by simp⟩
      rw [finrank_lieStabGL2_of_gl2Equiv ht]; exact finrank_lieStabGL2_O
    | N =>
      refine ⟨by simp, fun _ ↦ ?_, by simp, by simp, by simp, by simp⟩
      rw [finrank_lieStabGL2_of_gl2Equiv ht]; exact finrank_lieStabGL2_N
    | III =>
      refine ⟨by simp, by simp, fun _ ↦ ⟨?_, ?_⟩, by simp, by simp, by simp⟩
      · rw [finrank_lieStabGL2_of_gl2Equiv ht]; exact finrank_lieStabGL2_III
      · exact (gl2Equiv_invI_zero_iff ht).mpr invI_repQuartic_III
    | D =>
      refine ⟨by simp, by simp, by simp, fun _ ↦ ⟨?_, ?_⟩, by simp, by simp⟩
      · rw [finrank_lieStabGL2_of_gl2Equiv ht]; exact finrank_lieStabGL2_D
      · intro hI; have h3 : (3 : K) = 0 := by
          rw [← invI_repQuartic_D (K := K)]; exact (gl2Equiv_invI_zero_iff ht).mp hI
        norm_num at h3
    | II =>
      refine ⟨by simp, by simp, by simp, by simp, fun _ ↦ ⟨?_, ?_⟩, by simp⟩
      · rw [finrank_lieStabGL2_of_gl2Equiv ht]; exact finrank_lieStabGL2_II
      · exact (gl2Equiv_disc_zero_iff ht).mpr (by rw [invI_repQuartic_II, invJ_repQuartic_II]; ring)
    | I =>
      refine ⟨by simp, by simp, by simp, by simp, by simp, fun _ ↦ ?_⟩
      obtain ⟨μ, hμ, hEq⟩ := ht
      intro hd0
      have hd' : invI (repQuartic .I μ) ^ 3 - 27 * invJ (repQuartic .I μ) ^ 2 = 0 :=
        (gl2Equiv_disc_zero_iff hEq).mp hd0
      rw [disc_repQuartic_I] at hd'
      exact hμ (sq_eq_zero_iff.mp hd')
  have p1 := hfin t₁ h₁
  have p2 := hfin t₂ h₂
  -- Discriminant vanishes for all types except I
  have hdisc0 : ∀ t, t ≠ .I → HasPetrovType M t → invI M ^ 3 - 27 * invJ M ^ 2 = 0 := by
    intro t ht hM
    cases t with
    | O => exact (gl2Equiv_disc_zero_iff hM).mpr (by simp [repQuartic, invI, invJ])
    | N => exact (gl2Equiv_disc_zero_iff hM).mpr (by simp [repQuartic, invI, invJ])
    | III => exact (gl2Equiv_disc_zero_iff hM).mpr (by simp [repQuartic, invI, invJ])
    | D => exact (gl2Equiv_disc_zero_iff hM).mpr (by rw [invI_repQuartic_D, invJ_repQuartic_D]; ring)
    | II => exact (gl2Equiv_disc_zero_iff hM).mpr (by rw [invI_repQuartic_II, invJ_repQuartic_II]; ring)
    | I => exact (ht rfl).elim
  cases t₁ <;> cases t₂ <;> first
    | rfl
    | exact absurd (hdisc0 _ (by decide) h₂) (p1.2.2.2.2.2 rfl)
    | exact absurd (hdisc0 _ (by decide) h₁) (p2.2.2.2.2.2 rfl)
    | (have hA := p1.1 rfl; first
        | (have hB := p2.2.1 rfl; omega)
        | (have hB := (p2.2.2.1 rfl).1; omega)
        | (have hB := (p2.2.2.2.1 rfl).1; omega)
        | (have hB := (p2.2.2.2.2.1 rfl).1; omega))
    | (have hA := p1.2.1 rfl; first
        | (have hB := p2.1 rfl; omega)
        | (have hB := (p2.2.2.1 rfl).1; omega)
        | (have hB := (p2.2.2.2.1 rfl).1; omega)
        | (have hB := (p2.2.2.2.2.1 rfl).1; omega))
    | (have hA := p1.2.2.1 rfl; first
        | (have hB := p2.1 rfl; omega)
        | (have hB := p2.2.1 rfl; omega)
        | exact absurd hA.2 (p2.2.2.2.1 rfl).2
        | (have hB := (p2.2.2.2.2.1 rfl).1; omega))
    | (have hA := p1.2.2.2.1 rfl; first
        | (have hB := p2.1 rfl; omega)
        | (have hB := p2.2.1 rfl; omega)
        | exact absurd (p2.2.2.1 rfl).2 hA.2
        | (have hB := (p2.2.2.2.2.1 rfl).1; omega))
    | (have hA := (p1.2.2.2.2.1 rfl).1; first
        | (have hB := p2.1 rfl; omega)
        | (have hB := p2.2.1 rfl; omega)
        | (have hB := (p2.2.2.1 rfl).1; omega)
        | (have hB := (p2.2.2.2.1 rfl).1; omega))

end PetrovUniqueness

section PetrovExistence

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

omit [CharZero K] in
private theorem exists_fourth_root (a : K) : ∃ r : K, r ^ 4 = a := by
  obtain ⟨s, hs⟩ := exists_sq_eq a
  obtain ⟨r, hr⟩ := exists_sq_eq s
  exact ⟨r, by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr, hs]⟩

/-- Classification of any nonzero binary quartic with `M 0 = 0` and `M 1 = 0`. -/
private theorem hasPetrovType_of_m0_m1_zero {M : BinaryQuartic K}
    (h0 : M 0 = 0) (h1 : M 1 = 0) (hne : M ≠ 0) :
    ∃ t : PetrovType, HasPetrovType M t := by
  by_cases h2 : M 2 = 0
  · by_cases h3 : M 3 = 0
    · have h4 : M 4 ≠ 0 := by
        intro h4; apply hne; ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]
      obtain ⟨c, hc⟩ := exists_fourth_root (M 4)⁻¹
      have hc0 : c ≠ 0 := fun h ↦ inv_ne_zero h4 (by rw [← hc, h]; ring)
      refine ⟨.N, !![0, 1; c, 0], ?_, ?_⟩
      · rw [Matrix.det_fin_two]; exact isUnit_iff_ne_zero.mpr (by simp [hc0])
      · ext i; fin_cases i <;>
          simp [quarticComp, quarticPolar_expand, repQuartic, h0, h1, h2, h3]
        have hmul : M 4 * c ^ 4 = 1 := by rw [hc, mul_inv_cancel₀ h4]
        linear_combination hmul
    · let B₁ : Mat2 K := !![1, -M 4 / (4 * M 3); 0, 1]
      let B₂ : Mat2 K := !![0, (M 3)⁻¹; 1, 0]
      have hB1 : IsUnit B₁.det := by simp [B₁, Matrix.det_fin_two]
      have hB2 : IsUnit B₂.det := by
        rw [Matrix.det_fin_two]; simp [B₂, h3]
      refine ⟨.III, B₁ * B₂, by rw [Matrix.det_mul]; exact hB1.mul hB2, ?_⟩
      ext i; fin_cases i <;>
        simp [B₁, B₂, quarticComp, quarticPolar_expand, repQuartic, Matrix.mul_apply,
          Fin.sum_univ_two, h0, h1, h2, mul_inv_cancel₀ h3]
      · field_simp [h3]; ring
  · let B₁ : Mat2 K := !![1, -M 3 / (3 * M 2); 0, 1]
    have hB1 : IsUnit B₁.det := by simp [B₁, Matrix.det_fin_two]
    set M' := quarticComp B₁ M
    have hM'0 : M' 0 = 0 := by
      simp [M', B₁, quarticComp, quarticPolar_expand, h0, h1]
    have hM'1 : M' 1 = 0 := by
      simp [M', B₁, quarticComp, quarticPolar_expand, h0, h1]
    have hM'2 : M' 2 = M 2 := by
      simp [M', B₁, quarticComp, quarticPolar_expand, h0, h1]
    have hM'3 : M' 3 = 0 := by
      simp [M', B₁, quarticComp, quarticPolar_expand, h0, h1]; field_simp [h2]; ring
    by_cases h4 : M' 4 = 0
    · obtain ⟨r, hr⟩ := exists_sq_eq (M 2)⁻¹
      have hr0 : r ≠ 0 := fun h ↦ inv_ne_zero h2 (by rw [← hr, h]; ring)
      have hEq1 : GL2Equiv M M' := ⟨B₁, hB1, rfl⟩
      have hEq2 : GL2Equiv M' (repQuartic .D 0) := by
        refine ⟨!![r, 0; 0, 1], ?_, ?_⟩
        · rw [Matrix.det_fin_two]; exact isUnit_iff_ne_zero.mpr (by simp [hr0])
        · ext i; fin_cases i <;>
            simp [quarticComp, quarticPolar_expand, repQuartic, hM'0, hM'1, hM'2, hM'3, h4]
          have hmul : M 2 * r ^ 2 = 1 := by rw [hr, mul_inv_cancel₀ h2]
          linear_combination hmul
      exact ⟨.D, hEq1.trans hEq2⟩
    · obtain ⟨r, hr⟩ := exists_fourth_root (M' 4)⁻¹
      have hr0 : r ≠ 0 := fun h ↦ inv_ne_zero h4 (by rw [← hr, h]; ring)
      obtain ⟨s, hs⟩ := exists_sq_eq (M 2 * r ^ 2)⁻¹
      have hs0 : s ≠ 0 :=
        fun h ↦ inv_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 hr0)) (by rw [← hs, h]; ring)
      have hEq1 : GL2Equiv M M' := ⟨B₁, hB1, rfl⟩
      have hEq2 : GL2Equiv M' (repQuartic .II 0) := by
        refine ⟨!![0, s; r, 0], ?_, ?_⟩
        · rw [Matrix.det_fin_two]; exact isUnit_iff_ne_zero.mpr (by simp [hr0, hs0])
        · ext i; fin_cases i <;>
            simp [quarticComp, quarticPolar_expand, repQuartic, hM'0, hM'1, hM'2, hM'3]
          · have hmul : M' 4 * r ^ 4 = 1 := by rw [hr, mul_inv_cancel₀ h4]
            linear_combination hmul
          · have hmul : M 2 * r ^ 2 * s ^ 2 = 1 := by
              rw [hs, mul_inv_cancel₀ (mul_ne_zero h2 (pow_ne_zero 2 hr0))]
            linear_combination hmul
      exact ⟨.II, hEq1.trans hEq2⟩

/-- Classification of any binary quartic with `M 0 = 0`, `M 4 = 0`, and `M 1 ≠ 0`. -/
private theorem hasPetrovType_of_m0_m4_zero {M : BinaryQuartic K}
    (h0 : M 0 = 0) (h4 : M 4 = 0) (h1 : M 1 ≠ 0) :
    ∃ t : PetrovType, HasPetrovType M t := by
  by_cases h3 : M 3 = 0
  · by_cases h2 : M 2 = 0
    · refine ⟨.III, !![1, 0; 0, (M 1)⁻¹], ?_, ?_⟩
      · rw [Matrix.det_fin_two]; simp [h1]
      · ext i; fin_cases i <;>
          simp [quarticComp, quarticPolar_expand, repQuartic, h0, h2, h3, h4]
        exact mul_inv_cancel₀ h1
    · let B : Mat2 K := !![0, 1; 1, 0]
      have hB : IsUnit B.det := by rw [Matrix.det_fin_two]; simp [B]
      set M' := quarticComp B M
      have hM'0 : M' 0 = 0 := by simp [M', B, quarticComp, quarticPolar_expand, h4]
      have hM'1 : M' 1 = 0 := by simp [M', B, quarticComp, quarticPolar_expand, h3]
      have hM'ne : M' ≠ 0 := by
        intro h; have := congrFun h 2
        simp [M', B, quarticComp, quarticPolar_expand] at this
        exact h2 this
      obtain ⟨t, ht⟩ := hasPetrovType_of_m0_m1_zero hM'0 hM'1 hM'ne
      have hEq : GL2Equiv M M' := ⟨B, hB, rfl⟩
      cases t with
      | O => exact ⟨.O, hEq.trans ht⟩
      | N => exact ⟨.N, hEq.trans ht⟩
      | III => exact ⟨.III, hEq.trans ht⟩
      | D => exact ⟨.D, hEq.trans ht⟩
      | II => exact ⟨.II, hEq.trans ht⟩
      | I => obtain ⟨μ, hμ, hM'⟩ := ht; exact ⟨.I, μ, hμ, hEq.trans hM'⟩
  · set Δ := 9 * M 2 ^ 2 - 16 * M 1 * M 3
    by_cases hΔ : Δ = 0
    · let r := -(3 * M 2) / (4 * M 1)
      let B : Mat2 K := !![r, 1; 1, 0]
      have hB : IsUnit B.det := by rw [Matrix.det_fin_two]; simp [B]
      set M' := quarticComp B M
      have hM'0 : M' 0 = 0 := by
        have h : M' 0 = (3 * M 2) / (16 * M 1 ^ 2) * Δ := by
          simp [M', B, r, Δ, quarticComp, quarticPolar_expand, h0, h4]
          field_simp [h1]; ring
        rw [h, hΔ, mul_zero]
      have hM'1 : M' 1 = 0 := by
        have h : M' 1 = -Δ / (16 * M 1) := by
          simp [M', B, r, Δ, quarticComp, quarticPolar_expand, h0, h4]
          field_simp [h1]; ring
        simp [h, hΔ]
      have hM'ne : M' ≠ 0 := by
        intro hz
        have hM0 := (gl2Equiv_zero_iff ⟨B, hB, rfl⟩).mpr hz
        exact h1 (congrFun hM0 1)
      obtain ⟨t, ht⟩ := hasPetrovType_of_m0_m1_zero hM'0 hM'1 hM'ne
      have hEq : GL2Equiv M M' := ⟨B, hB, rfl⟩
      cases t with
      | O => exact ⟨.O, hEq.trans ht⟩
      | N => exact ⟨.N, hEq.trans ht⟩
      | III => exact ⟨.III, hEq.trans ht⟩
      | D => exact ⟨.D, hEq.trans ht⟩
      | II => exact ⟨.II, hEq.trans ht⟩
      | I => obtain ⟨μ, hμ, hM'⟩ := ht; exact ⟨.I, μ, hμ, hEq.trans hM'⟩
    · -- Generic type I: `4 M₁ x² + 6 M₂ x y + 4 M₃ y²` has two distinct nonzero roots
      obtain ⟨s, hs⟩ := exists_sq_eq (M 1 / M 3)
      have hs0 : s ≠ 0 := fun h ↦ div_ne_zero h1 h3 (by rw [← hs, h]; ring)
      let B₁ : Mat2 K := !![1, 1; s, -s]
      have hB1 : IsUnit B₁.det := by
        rw [Matrix.det_fin_two]; exact isUnit_iff_ne_zero.mpr (by
          simp only [B₁, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
          intro h; apply hs0; linear_combination -h / 2)
      set M₁ := quarticComp B₁ M
      have hM₁1 : M₁ 1 = 0 := by
        simp [M₁, B₁, quarticComp, quarticPolar_expand, h0, h4]
        ring_nf; rw [show s ^ 3 = s * s ^ 2 by ring, hs]; field_simp [h3]; ring
      have hM₁3 : M₁ 3 = 0 := by
        simp [M₁, B₁, quarticComp, quarticPolar_expand, h0, h4]
        ring_nf; rw [show s ^ 3 = s * s ^ 2 by ring, hs]; field_simp [h3]; ring
      have hprod : M₁ 0 * M₁ 4 = 4 * M 1 ^ 2 / M 3 ^ 2 * Δ := by
        simp [M₁, B₁, Δ, quarticComp, quarticPolar_expand, h0, h4]
        ring_nf
        rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, show s ^ 6 = (s ^ 2) ^ 3 by ring, hs]
        field_simp [h3]; ring
      have hprod_ne : M₁ 0 * M₁ 4 ≠ 0 := by
        rw [hprod]
        exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h1))
          (pow_ne_zero 2 h3)) hΔ
      have hM₁0 : M₁ 0 ≠ 0 := left_ne_zero_of_mul hprod_ne
      have hM₁4 : M₁ 4 ≠ 0 := right_ne_zero_of_mul hprod_ne
      obtain ⟨r₀, hr₀⟩ := exists_fourth_root (M₁ 0)⁻¹
      obtain ⟨r₄, hr₄⟩ := exists_fourth_root (M₁ 4)⁻¹
      have hr₀0 : r₀ ≠ 0 := fun h ↦ inv_ne_zero hM₁0 (by rw [← hr₀, h]; ring)
      have hr₄0 : r₄ ≠ 0 := fun h ↦ inv_ne_zero hM₁4 (by rw [← hr₄, h]; ring)
      let B₂ : Mat2 K := !![r₀, 0; 0, r₄]
      have hB2 : IsUnit B₂.det := by
        rw [Matrix.det_fin_two]; exact isUnit_iff_ne_zero.mpr (by simp [B₂, hr₀0, hr₄0])
      set μ := M₁ 2 * r₀ ^ 2 * r₄ ^ 2
      have hEq : GL2Equiv M (repQuartic .I μ) := by
        refine ⟨B₁ * B₂, by rw [Matrix.det_mul]; exact hB1.mul hB2, ?_⟩
        rw [quarticComp_mul]
        change quarticComp B₂ M₁ = repQuartic .I μ
        ext i; fin_cases i <;>
          simp [B₂, μ, quarticComp, quarticPolar_expand, repQuartic, hM₁1, hM₁3]
        · have h := mul_inv_cancel₀ hM₁0; rw [← hr₀] at h; linear_combination h
        · ring
        · have h := mul_inv_cancel₀ hM₁4; rw [← hr₄] at h; linear_combination h
      have hdisc_M : invI M ^ 3 - 27 * invJ M ^ 2 = 4 * M 1 ^ 2 * M 3 ^ 2 * Δ := by
        simp [invI, invJ, Δ, h0, h4]; ring
      have hdisc_ne : invI M ^ 3 - 27 * invJ M ^ 2 ≠ 0 := by
        rw [hdisc_M]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h1))
          (pow_ne_zero 2 h3)) hΔ
      have hμ_ne : (1 : K) - 9 * μ ^ 2 ≠ 0 := by
        intro hz
        apply hdisc_ne
        exact (gl2Equiv_disc_zero_iff hEq).mpr (by rw [disc_repQuartic_I, hz]; ring)
      exact ⟨.I, μ, hμ_ne, hEq⟩

/-- Existence of a root for any binary quartic `M` (`M 0 = 0` after `GL₂(K)` action). -/
private theorem exists_gl2Equiv_m0_zero (M : BinaryQuartic K) :
    ∃ M' : BinaryQuartic K, GL2Equiv M M' ∧ M' 0 = 0 := by
  by_cases h0 : M 0 = 0
  · exact ⟨M, GL2Equiv.refl M, h0⟩
  · let p : K[X] := C (M 0) * X ^ 4 + C (4 * M 1) * X ^ 3 + C (6 * M 2) * X ^ 2 +
        C (4 * M 3) * X + C (M 4)
    have hp_deg : p.degree ≠ 0 := by
      have h4 : p.coeff 4 = M 0 := by
        simp only [p, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
        norm_num
      have hge : 4 ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [h4]; exact h0)
      intro hdeg0
      have : p.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hdeg0)
      omega
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hp_deg
    let B : Mat2 K := !![r, 1; 1, 0]
    have hB : IsUnit B.det := by rw [Matrix.det_fin_two]; simp [B]
    refine ⟨quarticComp B M, ⟨B, hB, rfl⟩, ?_⟩
    have hev : p.eval r = 0 := hr
    simp only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hev
    simp only [B, quarticComp, quarticPolar_expand, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
    linear_combination hev

/-- Every binary quartic over an algebraically closed field of characteristic `0` has a
unique Petrov type in `{O, N, III, D, II, I}`. -/
theorem existsUnique_petrovType (M : BinaryQuartic K) :
    ∃! t : PetrovType, HasPetrovType M t := by
  suffices ∃ t : PetrovType, HasPetrovType M t by
    obtain ⟨t, ht⟩ := this
    exact ⟨t, ht, fun t' ht' ↦ petrovType_unique ht' ht⟩
  by_cases hM : M = 0
  · refine ⟨.O, ?_⟩
    have hrep : (0 : BinaryQuartic K) = repQuartic .O 0 := by
      ext i; fin_cases i <;> rfl
    rw [hM, hrep]; exact GL2Equiv.refl _
  obtain ⟨M₁, hEq1, hM₁0⟩ := exists_gl2Equiv_m0_zero M
  have hM₁_ne : M₁ ≠ 0 := fun h ↦ hM ((gl2Equiv_zero_iff hEq1).mpr h)
  have hlift : ∀ {M' : BinaryQuartic K}, GL2Equiv M M' →
      (∃ t : PetrovType, HasPetrovType M' t) → ∃ t : PetrovType, HasPetrovType M t := by
    intro M' hEq ⟨t, ht⟩
    cases t with
    | O => exact ⟨.O, hEq.trans ht⟩
    | N => exact ⟨.N, hEq.trans ht⟩
    | III => exact ⟨.III, hEq.trans ht⟩
    | D => exact ⟨.D, hEq.trans ht⟩
    | II => exact ⟨.II, hEq.trans ht⟩
    | I => obtain ⟨μ, hμ, hM'⟩ := ht; exact ⟨.I, μ, hμ, hEq.trans hM'⟩
  by_cases hM₁1 : M₁ 1 = 0
  · exact hlift hEq1 (hasPetrovType_of_m0_m1_zero hM₁0 hM₁1 hM₁_ne)
  · -- Find a root `r₁` of the cubic `4 M₁ 1 X³ + 6 M₁ 2 X² + 4 M₁ 3 X + M₁ 4`
    let q : K[X] := C (4 * M₁ 1) * X ^ 3 + C (6 * M₁ 2) * X ^ 2 + C (4 * M₁ 3) * X + C (M₁ 4)
    have hq_deg : q.degree ≠ 0 := by
      have h3 : q.coeff 3 = 4 * M₁ 1 := by
        simp only [q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
        norm_num
      have hge : 3 ≤ q.natDegree := Polynomial.le_natDegree_of_ne_zero (by
        rw [h3]; exact mul_ne_zero (by norm_num) hM₁1)
      intro hdeg0
      have : q.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hdeg0)
      omega
    obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root q hq_deg
    let B : Mat2 K := !![1, r₁; 0, 1]
    have hB : IsUnit B.det := by simp [B, Matrix.det_fin_two]
    set M₂ := quarticComp B M₁
    have hM₂0 : M₂ 0 = 0 := by simp [M₂, B, quarticComp, quarticPolar_expand, hM₁0]
    have hM₂1 : M₂ 1 = M₁ 1 := by simp [M₂, B, quarticComp, quarticPolar_expand, hM₁0]
    have hM₂4 : M₂ 4 = 0 := by
      have hev : q.eval r₁ = 0 := hr₁
      simp only [q, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hev
      have h : M₂ 4 = 4 * M₁ 1 * r₁ ^ 3 + 6 * M₁ 2 * r₁ ^ 2 + 4 * M₁ 3 * r₁ + M₁ 4 := by
        simp [M₂, B, quarticComp, quarticPolar_expand, hM₁0]; ring
      rw [h]; exact hev
    exact hlift (hEq1.trans ⟨B, hB, rfl⟩)
      (hasPetrovType_of_m0_m4_zero hM₂0 hM₂4 (by change M₂ 1 ≠ 0; rw [hM₂1]; exact hM₁1))

end PetrovExistence

section DFQuarticsAndModulus

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem gl2Equiv_dfMod : GL2Equiv (![0, -1, 0, 0, 0] : BinaryQuartic K) (repQuartic .III 0) := by
  refine ⟨!![1, 0; 0, -1], ?_, ?_⟩
  · rw [Matrix.det_fin_two]; simp
  · ext i; fin_cases i <;> simp [quarticComp, quarticPolar_expand, repQuartic]

theorem gl2Equiv_df1 :
    GL2Equiv (![0, 0, (2 / 3 : K), 0, 0] : BinaryQuartic K) (repQuartic .D 0) := by
  obtain ⟨r, hr⟩ := exists_sq_eq (3 / 2 : K)
  have hr0 : r ≠ 0 := fun h ↦ by
    have : (3 / 2 : K) = 0 := by rw [← hr, h]; ring
    norm_num at this
  refine ⟨!![1, 0; 0, r], ?_, ?_⟩
  · rw [Matrix.det_fin_two]; exact isUnit_iff_ne_zero.mpr (by simp [hr0])
  · ext i; fin_cases i <;> simp [quarticComp, quarticPolar_expand, repQuartic]
    linear_combination (2 / 3 : K) * hr

theorem gl2Equiv_dfHus :
    GL2Equiv (![-1, 0, -(2 / 3 : K), 0, 0] : BinaryQuartic K) (repQuartic .II 0) := by
  obtain ⟨iK, hiK⟩ := exists_sq_eq (-1 : K)
  obtain ⟨w, hw⟩ := exists_sq_eq iK
  obtain ⟨v, hv⟩ := exists_sq_eq ((3 / 2 : K) * iK)
  have hi0 : iK ≠ 0 := fun h ↦ by
    have : (-1 : K) = 0 := by rw [← hiK, h]; ring
    norm_num at this
  have hw0 : w ≠ 0 := fun h ↦ hi0 (by rw [← hw, h]; ring)
  have hv0 : v ≠ 0 := fun h ↦ mul_ne_zero (by norm_num : (3 / 2 : K) ≠ 0) hi0 (by rw [← hv, h]; ring)
  refine ⟨!![w, 0; 0, v], ?_, ?_⟩
  · rw [Matrix.det_fin_two]; exact isUnit_iff_ne_zero.mpr (by simp [hw0, hv0])
  · ext i; fin_cases i <;> simp [quarticComp, quarticPolar_expand, repQuartic]
    · have hw4 : w ^ 4 = -1 := by linear_combination (w ^ 2 + iK) * hw + hiK
      linear_combination -hw4
    · have hwv : w ^ 2 * v ^ 2 = -(3 / 2 : K) := by
        rw [hw, hv]; linear_combination (3 / 2 : K) * hiK
      linear_combination -(2 / 3 : K) * hwv

/-- Every type-`I` canonical quartic `repQuartic .I μ` (`1 - 9 μ² ≠ 0`) is `GL₂(K)`-equivalent
to `df6Quartic (1 - 3 μ) (1 + 3 μ)`. -/
theorem gl2Equiv_df6Quartic_repI {μ : K} (hμ : (1 : K) - 9 * μ ^ 2 ≠ 0) :
    GL2Equiv (df6Quartic (1 - 3 * μ) (1 + 3 * μ)) (repQuartic .I μ) := by
  have hα : 1 - 3 * μ ≠ 0 := fun h ↦ hμ (by linear_combination (1 + 3 * μ) * h)
  have hβ : 1 + 3 * μ ≠ 0 := fun h ↦ hμ (by linear_combination (1 - 3 * μ) * h)
  have h2 : (1 - 3 * μ) + (1 + 3 * μ) = (2 : K) := by ring
  obtain ⟨s, hs⟩ := exists_sq_eq (9 * μ ^ 2 - 1)
  have hs0 : s ≠ 0 := fun h ↦ hμ (by
    have : 9 * μ ^ 2 - 1 = 0 := by rw [← hs, h]; ring
    linear_combination -this)
  let B₁ : Mat2 K := !![1, 1; s, -s]
  have hB1 : IsUnit B₁.det := by
    rw [Matrix.det_fin_two]; exact isUnit_iff_ne_zero.mpr (by
      simp only [B₁, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      intro h; apply hs0; linear_combination -h / 2)
  set M₁ := quarticComp B₁ (df6Quartic (1 - 3 * μ) (1 + 3 * μ))
  have hM₁0 : M₁ 0 = 4 * (3 * μ + s) := by
    simp only [M₁, B₁, df6Quartic, quarticComp, quarticPolar_expand, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, h2]
    field_simp [hα, hβ]; ring_nf
    rw [show s ^ 3 = s * s ^ 2 by ring, hs]; ring
  have hM₁1 : M₁ 1 = 0 := by
    simp only [M₁, B₁, df6Quartic, quarticComp, quarticPolar_expand, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, h2]
    field_simp [hα, hβ]; ring_nf
    rw [show s ^ 3 = s * s ^ 2 by ring, hs]; ring
  have hM₁2 : M₁ 2 = -4 * μ := by
    simp only [M₁, B₁, df6Quartic, quarticComp, quarticPolar_expand, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, h2]
    field_simp [hα, hβ]; ring_nf; rw [hs]; ring
  have hM₁3 : M₁ 3 = 0 := by
    simp only [M₁, B₁, df6Quartic, quarticComp, quarticPolar_expand, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, h2]
    field_simp [hα, hβ]; ring_nf
    rw [show s ^ 3 = s * s ^ 2 by ring, hs]; ring
  have hM₁4 : M₁ 4 = 4 * (3 * μ - s) := by
    simp only [M₁, B₁, df6Quartic, quarticComp, quarticPolar_expand, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, h2]
    field_simp [hα, hβ]; ring_nf
    rw [show s ^ 3 = s * s ^ 2 by ring, hs]; ring
  have hprod : M₁ 0 * M₁ 4 = 16 := by
    rw [hM₁0, hM₁4]; linear_combination -16 * hs
  have hM₁0_ne : M₁ 0 ≠ 0 := left_ne_zero_of_mul (by rw [hprod]; norm_num)
  obtain ⟨r₀, hr₀⟩ := exists_fourth_root (M₁ 0)⁻¹
  have hr₀0 : r₀ ≠ 0 := fun h ↦ inv_ne_zero hM₁0_ne (by rw [← hr₀, h]; ring)
  obtain ⟨r₄, hr₄⟩ := exists_sq_eq (-(1 / 4 : K) * (r₀ ^ 2)⁻¹)
  have hr₄0 : r₄ ≠ 0 := fun h ↦ by
    have hz : -(1 / 4 : K) * (r₀ ^ 2)⁻¹ = 0 := by rw [← hr₄, h]; ring
    exact mul_ne_zero (by norm_num) (inv_ne_zero (pow_ne_zero 2 hr₀0)) hz
  let B₂ : Mat2 K := !![r₀, 0; 0, r₄]
  have hB2 : IsUnit B₂.det := by
    rw [Matrix.det_fin_two]; exact isUnit_iff_ne_zero.mpr (by simp [B₂, hr₀0, hr₄0])
  refine ⟨B₁ * B₂, by rw [Matrix.det_mul]; exact hB1.mul hB2, ?_⟩
  rw [quarticComp_mul]
  change quarticComp B₂ M₁ = repQuartic .I μ
  ext i; fin_cases i <;>
    simp [B₂, quarticComp, quarticPolar_expand, repQuartic, hM₁1, hM₁2, hM₁3]
  · have h := mul_inv_cancel₀ hM₁0_ne; rw [← hr₀] at h; linear_combination h
  · have hr2 : r₀ ^ 2 * r₄ ^ 2 = -(1 / 4 : K) := by
      rw [hr₄]; field_simp [hr₀0]
    linear_combination -4 * μ * hr2
  · have hr4_4 : M₁ 4 * r₄ ^ 4 = 1 := by
      have hsq : r₄ ^ 4 = (1 / 16 : K) * (r₀ ^ 4)⁻¹ := by
        rw [show r₄ ^ 4 = (r₄ ^ 2) ^ 2 by ring, hr₄]; field_simp [hr₀0]; ring
      rw [hsq, hr₀, inv_inv]; linear_combination (1 / 16 : K) * hprod
    linear_combination hr4_4

omit [IsAlgClosed K] in
theorem invI_df6Quartic {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α + β ≠ 0) :
    invI (df6Quartic α β) = 4 * (α ^ 2 + α * β + β ^ 2) / (3 * α ^ 2 * β ^ 2 * (α + β) ^ 2) := by
  simp only [df6Quartic, invI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue]
  field_simp [hα, hβ, hαβ]; ring

omit [IsAlgClosed K] in
theorem invJ_df6Quartic {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α + β ≠ 0) :
    invJ (df6Quartic α β) =
      -4 * (α - β) * (α + 2 * β) * (2 * α + β) / (27 * α ^ 3 * β ^ 3 * (α + β) ^ 3) := by
  simp only [df6Quartic, invJ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue]
  field_simp [hα, hβ, hαβ]; ring

omit [IsAlgClosed K] in
theorem disc_df6Quartic {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α + β ≠ 0) :
    invI (df6Quartic α β) ^ 3 - 27 * invJ (df6Quartic α β) ^ 2 =
      16 / (α ^ 4 * β ^ 4 * (α + β) ^ 4) := by
  rw [invI_df6Quartic hα hβ hαβ, invJ_df6Quartic hα hβ hαβ]
  field_simp [hα, hβ, hαβ]; ring

/-- Every nondegenerate general heavenly quartic `df6Quartic α β` has Petrov type `I`. -/
theorem hasPetrovType_df6Quartic {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α + β ≠ 0) :
    HasPetrovType (df6Quartic α β) .I := by
  obtain ⟨t, ht, _⟩ := existsUnique_petrovType (df6Quartic α β)
  have hdisc : invI (df6Quartic α β) ^ 3 - 27 * invJ (df6Quartic α β) ^ 2 ≠ 0 := by
    rw [disc_df6Quartic hα hβ hαβ]
    exact div_ne_zero (by norm_num)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hα) (pow_ne_zero 4 hβ)) (pow_ne_zero 4 hαβ))
  cases t with
  | O => exact absurd ((gl2Equiv_disc_zero_iff ht).mpr (by simp [repQuartic, invI, invJ])) hdisc
  | N => exact absurd ((gl2Equiv_disc_zero_iff ht).mpr (by simp [repQuartic, invI, invJ])) hdisc
  | III => exact absurd ((gl2Equiv_disc_zero_iff ht).mpr (by simp [repQuartic, invI, invJ])) hdisc
  | D => exact absurd ((gl2Equiv_disc_zero_iff ht).mpr (by rw [invI_repQuartic_D, invJ_repQuartic_D]; ring)) hdisc
  | II => exact absurd ((gl2Equiv_disc_zero_iff ht).mpr (by rw [invI_repQuartic_II, invJ_repQuartic_II]; ring)) hdisc
  | I => exact ht

omit [IsAlgClosed K] in
private theorem gl2Equiv_df6_scale {α β c : K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hαβ : α + β ≠ 0) (hc : c ≠ 0) :
    GL2Equiv (df6Quartic (c * α) (c * β)) (df6Quartic α β) := by
  refine ⟨!![1, 0; 0, c], ?_, ?_⟩
  · rw [Matrix.det_fin_two]; exact isUnit_iff_ne_zero.mpr (by simp [hc])
  · have hcαβ : c * α + c * β ≠ 0 := by
      rw [← mul_add]; exact mul_ne_zero hc hαβ
    ext i; fin_cases i
    · simp [df6Quartic, quarticComp, quarticPolar_expand]
    · simp [df6Quartic, quarticComp, quarticPolar_expand]; field_simp [hαβ, hcαβ]
    · simp [df6Quartic, quarticComp, quarticPolar_expand]; field_simp [hα, hβ, hαβ, hc, hcαβ]
    · simp [df6Quartic, quarticComp, quarticPolar_expand]; field_simp [hα, hβ, hαβ, hc, hcαβ]
    · simp [df6Quartic, quarticComp, quarticPolar_expand]

private theorem gl2Equiv_df6_swap01 {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α + β ≠ 0) :
    GL2Equiv (df6Quartic β α) (df6Quartic α β) := by
  obtain ⟨r, hr⟩ := exists_fourth_root (-1 : K)
  have hr0 : r ≠ 0 := fun h ↦ by
    have : (-1 : K) = 0 := by rw [← hr, h]; ring
    norm_num at this
  refine ⟨!![r, 0; 0, -r], ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    exact isUnit_iff_ne_zero.mpr (by simp [hr0])
  · have hβα : β + α ≠ 0 := by rwa [add_comm]
    ext i; fin_cases i
    · simp [df6Quartic, quarticComp, quarticPolar_expand]
    · simp [df6Quartic, quarticComp, quarticPolar_expand]; field_simp [hαβ, hβα]; ring_nf; rw [hr]; ring
    · simp [df6Quartic, quarticComp, quarticPolar_expand]; field_simp [hα, hβ, hαβ, hβα]; ring_nf; rw [hr]; ring
    · simp [df6Quartic, quarticComp, quarticPolar_expand]; field_simp [hα, hβ, hαβ, hβα]; ring_nf; rw [hr]; ring
    · simp [df6Quartic, quarticComp, quarticPolar_expand]

private theorem gl2Equiv_df6_swap12 {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α + β ≠ 0) :
    GL2Equiv (df6Quartic α (-(α + β))) (df6Quartic α β) := by
  obtain ⟨r, hr⟩ := exists_fourth_root (-1 : K)
  have hr0 : r ≠ 0 := fun h ↦ by
    have : (-1 : K) = 0 := by rw [← hr, h]; ring
    norm_num at this
  refine ⟨!![r, 0; α * r, -r], ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    exact isUnit_iff_ne_zero.mpr (by simp [hr0])
  · have hneg : -α - β ≠ 0 := by rw [show -α - β = -(α + β) by ring]; exact neg_ne_zero.mpr hαβ
    ext i; fin_cases i
    · simp [df6Quartic, quarticComp, quarticPolar_expand]; field_simp [hα, hβ, hαβ, hneg]; ring_nf; rw [hr]; field_simp [hneg]; ring
    · simp [df6Quartic, quarticComp, quarticPolar_expand]; field_simp [hα, hβ, hαβ, hneg]; ring_nf; rw [hr]; field_simp [hneg]; ring
    · simp [df6Quartic, quarticComp, quarticPolar_expand]; field_simp [hα, hβ, hαβ, hneg]; ring_nf; rw [hr]; field_simp [hneg]; ring
    · simp [df6Quartic, quarticComp, quarticPolar_expand]; field_simp [hα, hβ, hαβ, hneg]; ring_nf; rw [hr]; field_simp [hneg]; ring
    · simp [df6Quartic, quarticComp, quarticPolar_expand]

/-- Exact `S₃` projective permutation modulus for general heavenly quartics:
`df6Quartic α₁ β₁` and `df6Quartic α₂ β₂` are `GL₂(K)`-equivalent if and only if
the triples `(α₁, β₁, -(α₁ + β₁))` and `(α₂, β₂, -(α₂ + β₂))` agree up to a nonzero
scalar and a permutation in `S₃`. -/
theorem gl2Equiv_df6Quartic_iff {α₁ β₁ α₂ β₂ : K}
    (hα₁ : α₁ ≠ 0) (hβ₁ : β₁ ≠ 0) (hαβ₁ : α₁ + β₁ ≠ 0)
    (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0) (hαβ₂ : α₂ + β₂ ≠ 0) :
    GL2Equiv (df6Quartic α₁ β₁) (df6Quartic α₂ β₂) ↔ ParamPermEquiv α₁ β₁ α₂ β₂ := by
  constructor
  · rintro ⟨B, hB, hcomp⟩
    have hI := invI_quarticComp B (df6Quartic α₁ β₁)
    have hJ := invJ_quarticComp B (df6Quartic α₁ β₁)
    rw [hcomp] at hI hJ
    have hrat : invI (df6Quartic α₁ β₁) ^ 3 * invJ (df6Quartic α₂ β₂) ^ 2 -
        invI (df6Quartic α₂ β₂) ^ 3 * invJ (df6Quartic α₁ β₁) ^ 2 = 0 := by
      have h1 : B.det ^ 12 * (invI (df6Quartic α₁ β₁) ^ 3 * invJ (df6Quartic α₂ β₂) ^ 2 -
          invI (df6Quartic α₂ β₂) ^ 3 * invJ (df6Quartic α₁ β₁) ^ 2) = 0 := by
        rw [hI, hJ]; ring
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 12 hB.ne_zero)
    have hfac : invI (df6Quartic α₁ β₁) ^ 3 * invJ (df6Quartic α₂ β₂) ^ 2 -
        invI (df6Quartic α₂ β₂) ^ 3 * invJ (df6Quartic α₁ β₁) ^ 2 =
        (-1024 : K) * (α₁ * α₂ - β₁ * β₂) * (α₁ * β₂ - α₂ * β₁) *
          (α₁ * α₂ + α₁ * β₂ + α₂ * β₁) * (α₁ * α₂ + α₁ * β₂ + β₁ * β₂) *
          (α₁ * α₂ + α₂ * β₁ + β₁ * β₂) * (α₁ * β₂ + α₂ * β₁ + β₁ * β₂) /
          (729 * α₁ ^ 6 * α₂ ^ 6 * β₁ ^ 6 * β₂ ^ 6 * (α₁ + β₁) ^ 6 * (α₂ + β₂) ^ 6) := by
      rw [invI_df6Quartic hα₁ hβ₁ hαβ₁, invI_df6Quartic hα₂ hβ₂ hαβ₂,
        invJ_df6Quartic hα₁ hβ₁ hαβ₁, invJ_df6Quartic hα₂ hβ₂ hαβ₂]
      field_simp [hα₁, hβ₁, hαβ₁, hα₂, hβ₂, hαβ₂]; ring
    rw [hfac] at hrat
    have hden_ne : (729 : K) * α₁ ^ 6 * α₂ ^ 6 * β₁ ^ 6 * β₂ ^ 6 * (α₁ + β₁) ^ 6 * (α₂ + β₂) ^ 6 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) (pow_ne_zero 6 hα₁)) (pow_ne_zero 6 hα₂)) (pow_ne_zero 6 hβ₁))
        (pow_ne_zero 6 hβ₂)) (pow_ne_zero 6 hαβ₁)) (pow_ne_zero 6 hαβ₂)
    have hnum : (-1024 : K) * (α₁ * α₂ - β₁ * β₂) * (α₁ * β₂ - α₂ * β₁) *
        (α₁ * α₂ + α₁ * β₂ + α₂ * β₁) * (α₁ * α₂ + α₁ * β₂ + β₁ * β₂) *
        (α₁ * α₂ + α₂ * β₁ + β₁ * β₂) * (α₁ * β₂ + α₂ * β₁ + β₁ * β₂) = 0 :=
      (div_eq_zero_iff.mp hrat).resolve_right hden_ne
    simp only [mul_eq_zero] at hnum
    rcases hnum with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6)
    · norm_num at h0
    · refine ⟨α₁ / β₂, div_ne_zero hα₁ hβ₂, Equiv.swap 0 1, fun i ↦ ?_⟩
      fin_cases i <;> simp [Equiv.swap_apply_def] <;> field_simp [hβ₂] <;>
        first | linear_combination h1 | linear_combination -h1
    · refine ⟨α₁ / α₂, div_ne_zero hα₁ hα₂, Equiv.refl _, fun i ↦ ?_⟩
      fin_cases i <;> simp <;> field_simp [hα₂] <;>
        first | linear_combination h2 | linear_combination -h2
    · refine ⟨α₁ / α₂, div_ne_zero hα₁ hα₂, Equiv.swap 1 2, fun i ↦ ?_⟩
      fin_cases i <;> simp [Equiv.swap_apply_def] <;> field_simp [hα₂] <;>
        first | linear_combination h3 | linear_combination -h3
    · refine ⟨α₁ / β₂, div_ne_zero hα₁ hβ₂, Equiv.swap 0 1 * Equiv.swap 1 2, fun i ↦ ?_⟩
      fin_cases i <;> simp [Equiv.swap_apply_def] <;> field_simp [hβ₂] <;>
        first | linear_combination h4 | linear_combination -h4
    · refine ⟨β₁ / α₂, div_ne_zero hβ₁ hα₂, Equiv.swap 1 2 * Equiv.swap 0 1, fun i ↦ ?_⟩
      fin_cases i <;> simp [Equiv.swap_apply_def] <;> field_simp [hα₂] <;>
        first | linear_combination h5 | linear_combination -h5
    · refine ⟨β₁ / β₂, div_ne_zero hβ₁ hβ₂, Equiv.swap 0 2, fun i ↦ ?_⟩
      fin_cases i <;> simp [Equiv.swap_apply_def] <;> field_simp [hβ₂] <;>
        first | linear_combination h6 | linear_combination -h6
  · rintro ⟨c, hc, σ, hσ⟩
    have h0 := hσ 0
    have h1 := hσ 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h0 h1
    have hne : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    -- Every permutation of `Fin 3` is determined by the distinct pair `(σ 0, σ 1)`!
    have hgen01 : GL2Equiv (df6Quartic β₂ α₂) (df6Quartic α₂ β₂) :=
      gl2Equiv_df6_swap01 hα₂ hβ₂ hαβ₂
    have hgen12 : GL2Equiv (df6Quartic α₂ (-(α₂ + β₂))) (df6Quartic α₂ β₂) :=
      gl2Equiv_df6_swap12 hα₂ hβ₂ hαβ₂
    have hgen02 : GL2Equiv (df6Quartic (-(α₂ + β₂)) β₂) (df6Quartic α₂ β₂) := by
      have h1' : GL2Equiv (df6Quartic (-(α₂ + β₂)) β₂) (df6Quartic β₂ (-(α₂ + β₂))) :=
        gl2Equiv_df6_swap01 hβ₂ (neg_ne_zero.mpr hαβ₂)
          (by rw [show β₂ + -(α₂ + β₂) = -α₂ by ring]; exact neg_ne_zero.mpr hα₂)
      have h2' : GL2Equiv (df6Quartic β₂ (-(α₂ + β₂))) (df6Quartic β₂ α₂) := by
        rw [show -(α₂ + β₂) = -(β₂ + α₂) by ring]
        exact gl2Equiv_df6_swap12 hβ₂ hα₂ (by rwa [add_comm])
      exact (h1'.trans h2').trans hgen01
    have hgen012 : GL2Equiv (df6Quartic β₂ (-(α₂ + β₂))) (df6Quartic α₂ β₂) := by
      have h2' : GL2Equiv (df6Quartic β₂ (-(α₂ + β₂))) (df6Quartic β₂ α₂) := by
        rw [show -(α₂ + β₂) = -(β₂ + α₂) by ring]
        exact gl2Equiv_df6_swap12 hβ₂ hα₂ (by rwa [add_comm])
      exact h2'.trans hgen01
    have hgen021 : GL2Equiv (df6Quartic (-(α₂ + β₂)) α₂) (df6Quartic α₂ β₂) := by
      have h1' : GL2Equiv (df6Quartic (-(α₂ + β₂)) α₂) (df6Quartic α₂ (-(α₂ + β₂))) :=
        gl2Equiv_df6_swap01 hα₂ (neg_ne_zero.mpr hαβ₂)
          (by rw [show α₂ + -(α₂ + β₂) = -β₂ by ring]; exact neg_ne_zero.mpr hβ₂)
      exact h1'.trans hgen12
    generalize hσ0 : σ 0 = a at h0 hne
    generalize hσ1 : σ 1 = b at h1 hne
    fin_cases a <;> fin_cases b
    · exact absurd rfl hne
    · rw [h0, h1]; exact gl2Equiv_df6_scale hα₂ hβ₂ hαβ₂ hc
    · rw [h0, h1]
      exact (gl2Equiv_df6_scale hα₂ (neg_ne_zero.mpr hαβ₂)
        (by rw [show α₂ + -(α₂ + β₂) = -β₂ by ring]; exact neg_ne_zero.mpr hβ₂) hc).trans hgen12
    · rw [h0, h1]
      exact (gl2Equiv_df6_scale hβ₂ hα₂ (by rwa [add_comm]) hc).trans hgen01
    · exact absurd rfl hne
    · rw [h0, h1]
      exact (gl2Equiv_df6_scale hβ₂ (neg_ne_zero.mpr hαβ₂)
        (by rw [show β₂ + -(α₂ + β₂) = -α₂ by ring]; exact neg_ne_zero.mpr hα₂) hc).trans hgen012
    · rw [h0, h1]
      exact (gl2Equiv_df6_scale (neg_ne_zero.mpr hαβ₂) hα₂
        (by rw [show -(α₂ + β₂) + α₂ = -β₂ by ring]; exact neg_ne_zero.mpr hβ₂) hc).trans hgen021
    · rw [h0, h1]
      exact (gl2Equiv_df6_scale (neg_ne_zero.mpr hαβ₂) hβ₂
        (by rw [show -(α₂ + β₂) + β₂ = -α₂ by ring]; exact neg_ne_zero.mpr hα₂) hc).trans hgen02
    · exact absurd rfl hne

end DFQuarticsAndModulus

end Sma4D
