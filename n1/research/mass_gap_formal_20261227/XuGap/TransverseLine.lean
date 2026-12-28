import XuGap.ChargeFrame

/-!
# Both sites and both axes from a single physical spin action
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

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    (d : B.chargeLaw) (P : CapLift Z.action)
    {s one : V} {z : ℂ} (h : PointScalar F s) (k : ScalarIdentity F one)
    (hn : C.normalizedUnit one) (hs : C.HasParity false s)
    (hz : C.point s Z.fields.vacuum Z.fields.vacuum = z)
    (a : ∀ g, A.act g s = s) {u : WeylPair} (hu : spinRay u 0 = 1)
    {x : Spatial} (p : ⟪spaceVector x,spinRay u⟫_ℝ = 0)

def SpinMultiplet.transverse (A : SpinMultiplet C B R)
    (d : B.chargeLaw) (P : CapLift Z.action)
    (h : PointScalar F s) (k : ScalarIdentity F one)
    (hn : C.normalizedUnit one) (hs : C.HasParity false s)
    (hz : C.point s Z.fields.vacuum Z.fields.vacuum = z)
    (a : ∀ g, A.act g s = s) (hu : spinRay u 0 = 1)
    (p : ⟪spaceVector x,spinRay u⟫_ℝ = 0) :
    LineFrame C x u (s-z • one) (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u))
      (F.movingPrimitive (spaceVector x) u (spinPartner (conj u)) (R (dottedQuartic u))) :=
  A.line (SpinKinematics.all_frames d) P h k hn hs hz a (SpinKinematics.alignment d hu)
    (SpinKinematics.fixed_offset d hu p)

include A d P h k hn hs hz a hu p in
theorem SpinMultiplet.transverse_weight (hx : x ≠ 0) :
    let primitive := F.movingPrimitive (spaceVector x) u (spinPartner (conj u)) (R (dottedQuartic u))
    MovingSite F x u (spinPartner (conj u)) s (F.rayCurrent u)
      (F.oneForm (spaceVector x) (conj u)) primitive ∧
    EvenWeight Z 2 u (C.scaledM x (s-z • one) (F.rayCurrent u)
      (F.oneForm (spaceVector x) (conj u)) primitive) :=
  A.radial (SpinKinematics.all_frames d) P h k hn hs hz a (SpinKinematics.alignment d hu)
    (SpinKinematics.fixed_offset d hu p) hx

theorem transverse_half {w : Momentum} (hw : w 0 = 0) (e : ⟪w,spinRay u⟫_ℝ = 0) :
    ⟪spaceVector ((1/2:ℝ) • spatialPart w),spinRay u⟫_ℝ = 0 := by
  rw [spaceVector_half hw,real_inner_smul_left,e,mul_zero]

#print axioms XuGap.SpinMultiplet.transverse_weight
#print axioms XuGap.transverse_half

end XuGap
