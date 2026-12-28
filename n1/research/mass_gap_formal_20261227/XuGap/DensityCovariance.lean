import XuGap.VectorCovariance

/-!
# The exact pushforward of unbounded vacuum measures

Use both group directions. Each one-sided inequality is first
checked on an arbitrary fixed energy cutoff, with no uniformity
requirement for the distortion of different group elements.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}

    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {μ : Measure Momentum}

variable (C : MultipletChart Z F) (D : SpectralCoordinates J μ Y C.vacuumScope)
    {g : Λ} {v w : V}

theorem MultipletChart.contravariant.symm (h : C.contravariant g v w) :
    C.contravariant g⁻¹ w v := by
  intro a b
  have ha (x : J.resolution.smooth) :
      Z.action.transform g (Z.action.transform g⁻¹ x) = x :=
    Subtype.ext (Z.action.motion_inverse _ _)
  rw [h,ha,ha]

theorem MultipletChart.push_le (h : C.contravariant g v w) :
    C.density D w ≤ (C.density D v).map (Z.action.onMomenta g) := by
  apply C.density_le D
  intro e he
  obtain ⟨K,hk,ha⟩ := Z.action.bounded g⁻¹
  rw [← C.covariant_vacuum h he hk ha]
  refine (J.cut_measure_le e _).trans ?_
  rw [Z.action.vector_push,C.spectral_measure D (mul_nonneg hk he)]
  exact Measure.map_mono Measure.restrict_le_self (Z.action.onMomenta g).measurable

theorem MultipletChart.push_density (h : C.contravariant g v w) :
    (C.density D v).map (Z.action.onMomenta g) = C.density D w := by
  refine le_antisymm ?_ (C.push_le D h)
  have a := Measure.map_mono (C.push_le D (MultipletChart.contravariant.symm C h))
    (Z.action.onMomenta g).measurable
  rw [Measure.map_map (Z.action.onMomenta g).measurable
    (Z.action.onMomenta g⁻¹).measurable] at a
  have t : (Z.action.onMomenta g) ∘ (Z.action.onMomenta g⁻¹) = id :=
    funext (Z.action.onMomenta g).apply_symm_apply
  rwa [t,Measure.map_id] at a

#print axioms XuGap.MultipletChart.contravariant.symm
#print axioms XuGap.MultipletChart.push_le
#print axioms XuGap.MultipletChart.push_density

end XuGap
