import XuGap.AnnularWords
import XuGap.RadialDirections
import XuGap.PointParity

/-!
# The radial primitive needs only a local short-distance expansion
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

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable {R : PointLorentz C B} (r : RestAxes B u)


def ShortRadial (Y : SpecialTensor R) (s : V) :=
  ∀ x : Spatial, ‖x‖ = 1/2 → ∀ u, spinRay u 0 = 1 →
    ⟪spaceVector x,spinRay u⟫_ℝ = 0 → Nonempty (ShortExpansion J (Y.logPrimitive u x s))

theorem ShortRadial.inputs {Y : SpecialTensor R} (T : CapLift Z.action)
    (a₀ : ScalarSource C s l) (P : PointParity R) (g : ShortRadial Y s) :
    RadialInputs Y s := by
  intro x hn u hu hx
  have hx₀ : x ≠ 0 := by
    rintro rfl
    norm_num at hn
  have w := Y.motion T a₀ P.axial (B.rest hu) hx
  obtain ⟨A⟩ := g x hn u hu hx
  obtain ⟨k,U,hU⟩ := w.short_M hx₀ (C := C) A
  exact ⟨U,k,hU⟩

#print axioms XuGap.ShortRadial.inputs

end XuGap
