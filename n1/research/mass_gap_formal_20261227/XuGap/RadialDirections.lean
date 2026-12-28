import XuGap.OrientedBoost

/-!
# The radial expansion on arbitrary and aligned transverse segments

The same hypothesis on physical sites supplies the decompositions
in both coordinate systems. Their cut orders may differ.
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
variable {R : PointLorentz C B}
variable (A : SpecialTensor R)
variable (T : CapLift Z.action) (src : ScalarSource C s l)
  (p₀ : ∀ i j, C.HasParity false (F.J i j)) (r : RestAxes B u)
  (hx : ⟪spaceVector x,spinRay u⟫_ℝ = 0)

def SpecialTensor.logPrimitive (u : WeylPair) (x : Spatial) (s : V) :=
  C.logM x s (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) (A.primitive u x)

structure RadialOPE (A : SpecialTensor R) (x : Spatial) (s : V) (u : WeylPair) where
  word : WilsonWord (H →L[ℂ] H)
  order : ℕ
  along : WilsonAlong J order word (A.logPrimitive u x s)

def RadialInputs (A : SpecialTensor R) (s : V) :=
  ∀ x : Spatial, ‖x‖ = 1/2 → ∀ u, spinRay u 0 = 1 →
    ⟪spaceVector x,spinRay u⟫_ℝ = 0 → Nonempty (RadialOPE A x s u)

theorem RestAxes.site_image : spaceVector (r.site x) = r.isom (spaceVector x) :=
  spatial_of_zero_time (r.isom_time _)

theorem RestAxes.site_norm : ‖r.site x‖ = ‖x‖ := by
  rw [← spaceVector_norm,r.site_image,r.isom.norm_map,spaceVector_norm]

include hx in
theorem RestAxes.site_perp : ⟪spaceVector (r.site x),spinRay (spinUnit 0)⟫_ℝ = 0 := by
  rw [r.site_image,spinUnit_zero,r.longitudinal,hx]

variable {A}

include hx in
theorem RadialInputs.aligned (d : RadialInputs A s) (hn : ‖x‖ = 1/2) :
    Nonempty (RadialOPE A (r.site x) s (spinUnit 0)) :=
  d _ (r.site_norm.trans hn) _ (spinUnit_ray_time 0) (r.site_perp hx)

#print axioms XuGap.RestAxes.site_image
#print axioms XuGap.RestAxes.site_norm
#print axioms XuGap.RestAxes.site_perp
#print axioms XuGap.RadialInputs.aligned

end XuGap
