import XuGap.FixedSeparation

/-!
# The physical spin frame of a single oriented boost family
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
variable (R : PointLorentz C B)

omit [MeasurableSpace Λ] in
theorem ContinuumSector.core_scale (Z : ContinuumSector J Λ ι) (c : ℂ) (u : WeylPair) :
    Z.coreQ (c • u) = c • Z.coreQ u := (spinColumn Z.fields.susy.Q).map_smul c u

variable (r : RestAxes B u)

def RestAxes.frame (r : RestAxes B u) (R : PointLorentz C B) :
    SpinFrame Z u (spinUnit 0) where
  lab := r.lab
  axes := spinUnit_ray_time 0
  boost := r.boost
  spin e := by
    intro x
    rw [← r.left e,Z.core_scale,LinearMap.smul_apply,R.charge]

theorem RestAxes.alignment : (r.frame R).spinAligned B := r.left

theorem RestAxes.same_site (h : ⟪spaceVector x,spinRay u⟫_ℝ = 0) :
    (r.frame R).separation x (spatialPart (r.isom (spaceVector x))) := r.segment h

include R in
theorem PointLorentz.aligned : B.alignedRays :=
  fun _ h => ⟨_,(B.rest h).frame R,(B.rest h).alignment R⟩

include R in
theorem PointLorentz.vector (p : ∀ i j, C.HasParity false (F.J i j)) : C.axialVector :=
  MultipletChart.axial_slots p (R.current.orbit p R.aligned)

#print axioms XuGap.ContinuumSector.core_scale
#print axioms XuGap.RestAxes.alignment
#print axioms XuGap.RestAxes.same_site
#print axioms XuGap.PointLorentz.aligned
#print axioms XuGap.PointLorentz.vector

end XuGap
