import XuGap.PauliTransfer
import XuGap.PhysicalCircle

/-!
# Both multipliers under the reflection of a single spatial axis
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} {s f b : V} {v : ℂ} {u z : WeylPair}
  {K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H} {w : Momentum} {R S : ℝ} {χ : CompactTransfer}
open ContinuousLinearMap
variable {c δ : ℝ}

theorem CompactTransfer.flipped (χ : CompactTransfer) :
    χ.reflect.reflect.test = χ.test := by
  ext k
  change χ.f (pauliFlip (pauliFlip k)) = _
  rw [pauliFlip_twice]
  rfl

theorem CompactTransfer.flipped_root (χ : CompactTransfer) (v : ℂ) (w : Momentum) (a : ℝ) :
    (χ.reflect.root v (a • w)).test =
      (χ.root v (a • pauliFlip w)).reflect.test := by
  ext k
  change rootFactor v ⟪k,a • w⟫_ℝ * χ.f (pauliFlip k) =
    rootFactor v ⟪pauliFlip k,a • pauliFlip w⟫_ℝ * χ.f (pauliFlip k)
  rw [← map_smul,pauliFlip.inner_map_map]

theorem CompactTransfer.flipped_axis (χ : CompactTransfer) (u : WeylPair) :
    (χ.reflect.directional (spinRay u)).test =
      (χ.directional (spinRay (conj u))).reflect.test := by
  ext k
  change χ.f (pauliFlip k) * (⟪k,spinRay u⟫_ℝ : ℂ) =
    χ.f (pauliFlip k) * (⟪pauliFlip k,spinRay (conj u)⟫_ℝ : ℂ)
  rw [← pauliFlip_ray,pauliFlip.inner_map_map]

theorem CompactTransfer.flipped_patch (χ : CompactTransfer) (u : WeylPair)
    (h : ∀ k ∈ tsupport χ.f, ⟪k,spinRay (conj u)⟫_ℝ ≠ 0) :
    ∀ k ∈ tsupport χ.reflect.f, ⟪k,spinRay u⟫_ℝ ≠ 0 := by
  have a : tsupport χ.reflect.f ⊆ pauliFlip ⁻¹' tsupport χ.f := by
    apply closure_minimal _ (isClosed_tsupport _ |>.preimage pauliFlip.continuous)
    exact fun _ e => subset_closure e
  intro k hk
  have e := h (pauliFlip k) (a hk)
  rwa [← pauliFlip_ray,pauliFlip.inner_map_map] at e

omit [CompleteSpace H] in
theorem ShellTranslations.swap_read {P : ℝ → H →L[ℂ] H} {Ω : H}
    (T : ShellTranslations P Ω) (χ : CompactTransfer) :
    T.read χ.reflect.test = T.reflect.read χ.test := by
  rw [← T.reflect_read χ.reflect,χ.flipped]

#print axioms XuGap.CompactTransfer.flipped
#print axioms XuGap.CompactTransfer.flipped_root
#print axioms XuGap.CompactTransfer.flipped_axis
#print axioms XuGap.CompactTransfer.flipped_patch
#print axioms XuGap.ShellTranslations.swap_read

end XuGap
