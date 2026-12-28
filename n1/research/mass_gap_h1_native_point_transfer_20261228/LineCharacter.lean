import D4Bridge.HighestTensor
import D4Bridge.UniformOrbit

/-! Measure Bstar only on the subgroup that preserves the reference line. Recover its tensor in the same point space. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V}
    (par : testParity C) (det : slotDetection C) (cover : pointLabels C)
def lineCharacter (C : MultipletChart Z F) (B : SpinKinematics Z.action) : Prop :=
  ∀ g (t : ℂ), B.matrix g (spinUnit 0) = t • spinUnit 0 →
    C.contravariant g F.Bstar ((conj t)^4 • F.Bstar)

theorem tensor_character (base : R (dottedQuartic (spinUnit 0)) = F.Bstar)
    (law : C.quarticCovariance B R) : lineCharacter C B := by
  intro g t e
  have z := law g (spinUnit 0)
  rwa [e,dottedQuartic_scale,map_smul,base] at z

theorem point_expansion (poly : diagonalOrbits C B) (v : V) :
    ∃ (n : ℕ) (w : Fin n → List SpinEntry) (u : Fin n → V),
      ∀ g, pointAction par det cover g v = ∑ i, spinMonomial (B.matrix g) (w i) • u i := by
  obtain ⟨n,w,t⟩ := orbit_uniform (point_closed cover) poly v
  choose c hc using t
  obtain ⟨L,hL⟩ := (pointTests C).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (point_injective par det))
  let Y (i : Fin n) (x : J.resolution.smooth × J.resolution.smooth) := c x.1 x.2 i
  refine ⟨n,w,fun i => L (Y i),fun g => ?_⟩
  have e : pointTests C (pointAction par det cover g v) =
      ∑ i, spinMonomial (B.matrix g) (w i) • Y i := by
    funext x
    have b := (image_action par det cover g v (Z.action.transform g⁻¹ x.1)
      (Z.action.transform g⁻¹ x.2)).symm
    rw [Z.action.transform_inv,Z.action.transform_inv,hc] at b
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Y] using b
  have r := congrArg L e
  rw [← LinearMap.comp_apply,hL,LinearMap.id_apply,map_sum] at r
  simpa only [map_smul] using r

include par det cover in
theorem character_tensor (poly : diagonalOrbits C B) (ch : lineCharacter C B) :
    ∃ R : SpinSlots 1 5 →ₗ[ℂ] V,
      R (dottedQuartic (spinUnit 0)) = F.Bstar ∧ C.quarticCovariance B R := by
  obtain ⟨_,_,_,k⟩ := point_expansion par det cover poly F.Bstar
  have h : highestLine B (pointAction par det cover) F.Bstar :=
    fun g t hg => action_image par det cover (ch g t hg)
  obtain ⟨R,base,law⟩ := tensor_from_line _ _ h k
  refine ⟨R,base,fun g x => ?_⟩
  rw [← law]
  exact image_action par det cover g _

#print axioms XuGap.NativeSchwartz.lineCharacter
#print axioms XuGap.NativeSchwartz.tensor_character
#print axioms XuGap.NativeSchwartz.point_expansion
#print axioms XuGap.NativeSchwartz.character_tensor
end XuGap.NativeSchwartz
