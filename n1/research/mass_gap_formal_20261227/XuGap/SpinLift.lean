import XuGap.TensorLaw

/-!
# Lifts of the infinitesimal spin motions to the physical Lorentz group

No differentiability in the choice of lift is needed. The action
on the tensor space factors through the two by two matrix.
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

variable (B) in
def SpinKinematics.track (L : SpinPath) (z : ℂ) : Λ := (B.full _ (L.proper z)).choose

variable (B) in
theorem SpinKinematics.track_read (L : SpinPath) (z : ℂ) :
    B.matrix (B.track L z) = L.mat z := (B.full _ (L.proper z)).choose_spec

include D in
theorem TensorLaw.factors {g h : Λ} (a : B.matrix g = B.matrix h) : R.act g = R.act h := by
  apply B₀.ext
  intro k x
  suffices (R.act g).comp (B₀.inject k) = (R.act h).comp (B₀.inject k) from
    LinearMap.congr_fun this x
  apply spinPair_ext
  intro u d
  simp only [LinearMap.comp_apply,D.turn,a]

include D in
theorem TensorLaw.track_start (L : SpinPath) (v : V) :
    R.act (B.track L 0) v = v := by
  have e : B.matrix (B.track L 0) = B.matrix 1 := by
    rw [B.track_read,map_one]
    exact LinearMap.ext L.start
  rw [D.factors e,map_one,Module.End.one_apply]

include D in
theorem TensorLaw.pure_rate {L : SpinPath} (A : TensorRate L) (k : B₀.L.copy)
    (u d : WeylPair) (f : V →ₗ[ℂ] ℂ) :
    LeftSlope (fun z => f (R.act (B.track L z) (B₀.inject k (spinPairPower _ _ u d))))
      (f (B₀.axis A (B₀.inject k (spinPairPower _ _ u d)))) := by
  simp only [D.turn,B.track_read,B₀.axis_read]
  exact A.tested u d (f.comp (B₀.inject k))

#print axioms XuGap.SpinKinematics.track_read
#print axioms XuGap.TensorLaw.factors
#print axioms XuGap.TensorLaw.track_start
#print axioms XuGap.TensorLaw.pure_rate

end XuGap
