import XuGap.OrbitFamilies
import XuGap.SpinExponential

/-!
# The real tensor law supplies finite continuous orbits

For a group-valued family it suffices to have continuity of its two
spin columns. Continuity in the chosen covering group is unnecessary.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}
variable (D : TensorLaw P B₀)
variable {X : Type} [TopologicalSpace X]

theorem TensorBasis.angle_orbit (B₀ : TensorBasis V) (w : B₀.L.indices → ℂ)
    {z : X → ℂ} (hz : Continuous z) (v : V) :
    FiniteOrbit fun x => B₀.angle w (z x) v := by
  have hv : v ∈ Submodule.span ℂ (range B₀.basis) := by rw [B₀.basis.span_eq]; trivial
  refine FiniteOrbit.extend (fun x => B₀.angle w (z x)) ?_ hv
  rintro _ ⟨i,rfl⟩
  simp only [B₀.angle_basis]
  apply FiniteOrbit.line
  fun_prop

include D in
theorem TensorLaw.orbit {g : X → Λ} (h : ∀ v, Continuous fun x => B.matrix (g x) v)
    (v : V) : FiniteOrbit fun x => R.act (g x) v := by
  have hv : v ∈ Submodule.span ℂ (range B₀.basis) := by rw [B₀.basis.span_eq]; trivial
  refine FiniteOrbit.extend (fun x => R.act (g x)) ?_ hv
  rintro _ ⟨⟨k,i⟩,rfl⟩
  rw [← B₀.inject_unit]
  have hw : Pi.basisFun ℂ (B₀.L.places k) i ∈ Submodule.span ℂ
      (range fun p : WeylPair × WeylPair =>
        spinPairPower (B₀.L.undotted k) (B₀.L.dotted k) p.1 p.2) := by
    rw [spinPair_span]; trivial
  refine FiniteOrbit.extend (fun x => (R.act (g x)).comp (B₀.inject k)) ?_ hw
  rintro _ ⟨⟨u,d⟩,rfl⟩
  simp only [LinearMap.comp_apply,D.turn]
  apply FiniteOrbit.coords _ (B₀.inject k)
  intro j
  have k₁ := h u
  have k₂ := h (star d)
  simp only [spinPairPower,spinPower,dottedMap,LinearMap.coe_mk,AddHom.coe_mk,starRingEnd_apply]
  fun_prop

#print axioms XuGap.TensorBasis.angle_orbit
#print axioms XuGap.TensorLaw.orbit

end XuGap
