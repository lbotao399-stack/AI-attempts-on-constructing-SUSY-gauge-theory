import XuGap.BoostSymbol

/-!
# A longitudinal boost fixes the transverse plane on positions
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

theorem forwardBoost_plane {w : Momentum} (h : w 0 = 0) (p : w 3 = 0)
    (E : ℝ) (k : Momentum) :
    ⟪w,jointVector (forwardBoost E k)⟫_ℝ = ⟪w,k⟫_ℝ := by
  rw [PiLp.inner_apply,Fin.sum_univ_four,PiLp.inner_apply,Fin.sum_univ_four]
  simp only [RCLike.inner_apply,conj_trivial,h,p,mul_zero]
  rfl

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {g : Λ} {E : GapScale}
    (h : B.matrix g (spinUnit 0) = (boostFactor E (1/2))⁻¹ • spinUnit 0)
    (p : B.matrix g (spinUnit 1) = boostFactor E (1/2) • spinUnit 1)

include h p in
theorem SpinKinematics.boost_plane {w : Momentum} (t : w 0 = 0) (x : w 3 = 0) :
    Z.action.position g w = w := by
  apply ext_inner_right ℝ
  intro y
  obtain ⟨k,rfl⟩ := (Z.action.onMomenta g).surjective y
  rw [Z.action.exact_dual,SpinKinematics.boost_momentum h p,forwardBoost_plane t x]

variable {u : WeylPair} {r : Λ}
    (hu : spinRay u 0 = 1)
    (a : B.matrix r u = spinUnit 0) (b : B.matrix r (spinPartner u) = spinUnit 1)

include hu a b h p in
theorem SpinKinematics.boost_separation {x : Spatial} (k : ⟪spaceVector x,spinRay u⟫_ℝ = 0) :
    Z.action.position (g*r) (spaceVector x) =
      spaceVector (spatialPart (Z.action.position r (spaceVector x))) := by
  obtain ⟨t,y⟩ := SpinKinematics.to_plane hu a b k
  rw [Z.action.position_product,SpinKinematics.boost_plane h p t y,spaceVector_spatial t]

def SpinKinematics.adapt (hu : spinRay u 0 = 1)
    (a : B.matrix r u = spinUnit 0) (b : B.matrix r (spinPartner u) = spinUnit 1)
    (h : B.matrix g (spinUnit 0) = (boostFactor E (1/2))⁻¹ • spinUnit 0)
    (p : B.matrix g (spinUnit 1) = boostFactor E (1/2) • spinUnit 1) :
    AdaptedBoost Z.action E where
  g := g*r
  axes := Z.action.axesOfTime r (SpinKinematics.axes_time hu a b)
  time := SpinKinematics.axes_time hu a b
  map k := by
    have d := Z.action.onMomenta_mul g r k
    rw [SpinKinematics.boost_momentum h p] at d
    have m := congrArg splitPosition d
    change splitPosition (jointVector (Z.action.momentum (g*r) (splitPosition k))) = _ at m
    rw [split_joint,split_joint] at m
    exact m

#print axioms XuGap.forwardBoost_plane
#print axioms XuGap.SpinKinematics.boost_plane
#print axioms XuGap.SpinKinematics.boost_separation

end XuGap
