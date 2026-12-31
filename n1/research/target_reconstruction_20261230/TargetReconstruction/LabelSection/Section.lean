import TargetReconstruction.Statements.LabelSection

/-! # An equivariant section fixing the target labels -/

namespace TargetReconstruction

variable {R V : Type} [AddCommGroup R] [Module ℂ R] [AddCommGroup V] [Module ℂ V]

private lemma sectionOnLabels (π : R →ₗ[ℂ] V) (B : Submodule ℂ R)
    (onto : Function.Surjective π) (faithful : ∀ b ∈ B, π b = 0 → b = 0) :
    ∃ t : V →ₗ[ℂ] R, (∀ v, π (t v) = v) ∧ ∀ b ∈ B, t (π b) = b := by
  have hinj : LinearMap.ker (π.domRestrict B) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    exact fun b hb => Subtype.ext (faithful b b.property hb)
  let p := B.subtype ∘ₗ (π.domRestrict B).leftInverse
  obtain ⟨u, hu⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have hu' : ∀ v, π (u v) = v := LinearMap.ext_iff.mp hu
  refine ⟨p + u ∘ₗ (LinearMap.id - π ∘ₗ p), ?_, ?_⟩
  · intro v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_add, hu', add_sub_cancel]
  · intro b hb
    have hp : p (π b) = b :=
      congrArg B.subtype (LinearMap.leftInverse_apply_of_inj hinj ⟨b, hb⟩)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      hp, sub_self, map_zero, add_zero]

/-- Averaging over the finite group gives one equivariant section fixing all labels in the stable subspace. -/
theorem sectionFixing : SectionFixing := by
  intro E R V _ _ _ _ _ _ _ s π B semilinear onto kernel stable faithful
  letI := Fintype.ofFinite E
  obtain ⟨t, ht, fix⟩ := sectionOnLabels π B onto faithful
  have descend (g : E) (r : R) : π (g • t (π r)) = π (g • r) := by
    have h := kernel g (t (π r) - r) (by rw [map_sub, ht, sub_self])
    rwa [smul_sub, map_sub, sub_eq_zero] at h
  let T (g : E) : V →ₗ[ℂ] R :=
    { toFun := fun v => g⁻¹ • t (π (g • t v))
      map_add' := by
        intro v w
        simp only [map_add, smul_add]
      map_smul' := by
        intro z v
        have hz : s g⁻¹ (s g z) = z := by
          rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
          rfl
        simp only [map_smul, semilinear, hz, RingHom.id_apply] }
  have hT (g : E) (r : R) : T g (π r) = g⁻¹ • t (π (g • r)) := by
    change g⁻¹ • t (π (g • t (π r))) = _
    rw [descend]
  have hcard : (Fintype.card E : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨(Fintype.card E : ℂ)⁻¹ • ∑ g, T g, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨r, rfl⟩ := onto v
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, hT, descend, inv_smul_smul]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hcard]
  · intro g r
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, semilinear, map_inv₀, map_natCast]
    rw [Finset.smul_sum (r := g)]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ ?_
    intro h
    change T h (π (g • r)) = g • T (h * g) (π r)
    rw [hT, hT, mul_inv_rev, mul_smul, smul_inv_smul, mul_smul]
  · intro b hb
    have fixed (g : E) : T g (π b) = b := by rw [hT, fix _ (stable g b hb), inv_smul_smul]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, fixed]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hcard]

end TargetReconstruction
