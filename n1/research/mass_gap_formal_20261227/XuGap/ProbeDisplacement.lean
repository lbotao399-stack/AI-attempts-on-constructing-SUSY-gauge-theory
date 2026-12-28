import XuGap.DisplacementTests

/-!
# The separated angular displacement in fixed external probes

The relative sign between the two odd products is supplied by
the charge transfer. The same angular tests are used for both
the gradient and the even primitive.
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

variable {C} {u z : WeylPair} {s l v w a b : V} {t : ℝ}
    {I : Type} {P₀ : Separated I V} {L : I → ℝ → SpherePair V}
attribute [local instance] sphere_compact
variable {α : Type} {G : SphereFlows α} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A : AngleModes ρ G E)
variable [Fintype α]
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} (Y : SpecialTensor R) (src : ScalarSource C s l)
    (p₀ : ProbeWard P P₀ L) (hu : spinRay u 0 = 1)
variable (tr : AngularTranslation ρ G F L)

include tr src hu in
theorem ProbeWard.displacement (f : E) (k : I) :
    A.current L s (F.rayCurrent u) f k =ᶠ[atTop]
      A.angularN L F s (f,conj u) ((p₀.light u).move k) +
      A.angularM L Y s u f ((p₀.charge (oppositeColumn u)).move k) := by
  filter_upwards [tr.currents A k,(p₀.charge (oppositeColumn u)).modes A k,
    (p₀.light u).modes A k] with t h g w
  rw [h,Pi.add_apply,AngleModes.angularN,AngleModes.angularM,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [pairDiff,pairCurl,w,w,g,g,g,g]
  exact Y.pair_motion src hu P _ _

#print axioms XuGap.ProbeWard.displacement

end XuGap
