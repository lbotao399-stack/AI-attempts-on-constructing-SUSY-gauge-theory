import SelectedSector.Leibniz
import XuGap.PolynomialOrbitLift
import XuGap.WilsonAction
import XuGap.SpinCentral

/-! The central spin matrix fixes all spacetime positions. Its
polynomial pullback is therefore the identity on the full mode space.
Real covariance alone supplies the two other Wilson action rows. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}
attribute [local instance] sphere_compact
variable {α : Type} {ρ : SphereLaw} {G : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A : AngleModes ρ G E} [Fintype α]

theorem central_momentum (B : SpinKinematics Z.action) (k : Momentum) :
    Z.action.onMomenta B.central k = k := by
  apply momentumPair_ext
  intro u z
  simpa [B.central_matrix,dottedMap] using B.dual B.central k u z

theorem central_position (B : SpinKinematics Z.action) (x : Momentum) :
    Z.action.position B.central x = x := by
  apply ext_inner_left ℝ
  intro k
  simpa only [central_momentum] using spinPair_all B B.central k x

theorem central_entry (B : SpinKinematics Z.action) :
    Z.action.positionEntry B.central = wickMatrix (LinearIsometryEquiv.refl ℝ Momentum) := by
  funext j k
  rw [LorentzAction.positionEntry,central_position,wickMatrix,wickCoord]
  change (euclidAxis k j:ℂ) = wickHalf 0 j * (euclidAxis k j:ℂ) / wickHalf 0 k
  rw [euclidAxis_read]
  by_cases h : k = j
  · subst k
    simp [wickHalf_zero]
  simp [h]

omit [Fintype α] in
theorem central_pull (B : SpinKinematics Z.action) (Y : ModePolynomial A) :
    Y.pull (Z.action.positionEntry B.central) = 1 := by
  rw [central_entry]
  apply LinearMap.ext
  intro f
  apply A.val_ext
  intro ω
  rw [Y.pull_real]
  rfl

variable {W : PointRotation (F.rightHook.q (spinUnit 1))}
    {K : OrbitalLift A B} {O : WilsonTable E V}

omit [FiniteDimensional ℂ E] in
theorem wilson_action (D : TensorLaw P B₀) (h : W.act = B₀.axis diagonalRate)
    (hs : R.act B.central = P.sign) (hk : K.T B.central = 1)
    (cov : ∀ g j p v w, R.act g (O.op j p v w) =
      O.op j (modeLift (K.T g) p) (R.act g v) (R.act g w)) : WilsonAction P W K O where
  grade j p v w := by
    simpa only [hs,hk,modeLift_apply,Module.End.one_apply,Prod.mk.eta] using
      cov B.central j p v w
  rotate := cov
  cartan j v w := by
    rw [h]
    apply intertwiner_derivative D diagonalRate (O.op j (1,0)) _ v w
    intro g x y
    rw [cov,modeLift_apply,map_zero]

#print axioms XuGap.SelectedSector.central_momentum
#print axioms XuGap.SelectedSector.central_position
#print axioms XuGap.SelectedSector.central_entry
#print axioms XuGap.SelectedSector.central_pull
#print axioms XuGap.SelectedSector.wilson_action
end XuGap.SelectedSector
