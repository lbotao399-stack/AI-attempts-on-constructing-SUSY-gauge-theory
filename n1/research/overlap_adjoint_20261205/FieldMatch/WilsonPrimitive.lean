import ReferenceFrame

/-!
# The collision primitive is independent of the radial realization
-/
noncomputable section
open MeasureTheory Filter Topology Set
namespace XuGap
namespace EnergyUnits

variable {Ω A B I V Z E T W J : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {D : AngularExpansion Ω A B} {P : Separated I V} {S : DottedSpin V Z}
  {R : RotationFields V} {A' : RotationTests T} {φ : T →ₗ[ℂ] V →ₗ[ℂ] W} {z : Z}
  {fp : FinitePart}

variable {a : ReferenceMean S P fp} {g : DottedFrame S z R.q}
    {u : Fin 2 → ℂ} {C : PointBoost R.q} {shell : RotationShell R A' φ J}

theorem FrameData.fixed_primitive (h : FrameData a g u C shell)
    (K K' : UnitGradient D S P E) :
    (h.collision K).primitive = (h.collision K').primitive := by
  rfl

#print axioms XuGap.EnergyUnits.FrameData.fixed_primitive

end EnergyUnits
end XuGap
