import XuGap.RotationPosition
import XuGap.LocalRotation
import XuGap.LocalTranslation
import XuGap.FrameColumn

/-!
# The transverse rotations on a time-smeared vacuum vector

A choice of spin lifts is needed only at the identity of the rotation
group. All the continuity, spectral and anticommutator assertions below
are on the Hilbert space of the given sector.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E : ℝ}

structure CapLift (A : LorentzAction S L) where
  turn : ℝ → ℝ → L
  origin : turn 0 0 = 1
  cont : ContinuousAt (fun p : ℝ × ℝ => turn p.1 p.2) (0,0)
  rotates : ∀ u b, u^2 + b^2 ≤ 1 →
    A.momentum (turn u b) = spatialTurn (capTurn u b).symm

variable (T : CapLift A) (e : GapScale)

theorem CapLift.measure (u b : ℝ) (h : u^2 + b^2 ≤ 1)
    (v : H) (K : Set FourMomentum) (hk : MeasurableSet K) :
    ((S.rescale e).μ ((A.motion (T.turn u b)).W v)).real K =
      ((S.rescale e).μ v).real (turnSet u b K) := by
  simp only [measureReal_def,JointSpectrum.rescale,Measure.map_apply (rescaled_measurable _) hk,
    Measure.map_apply (rescaled_measurable _) (turnSet_measurable _ _ hk),
    (A.motion (T.turn u b)).push ((rescaled_measurable e) hk) v]
  apply congrArg ENNReal.toReal
  apply congrArg (S.μ v)
  ext p
  simp only [mem_preimage,T.rotates u b h,turnSet,spatialTurn,rescaledMomentum,map_smul]

variable [CompleteSpace H] {ι : Type} (X : ContinuumSector S L ι)
    {r : ℝ} {v w : H} (V : CapLift X.action)

theorem CapLift.reading (h : LocalVector X.fields (columnBall e r 0) true X.fields.vacuum v w)
    (u b : ℝ) (hu : u^2 + b^2 ≤ 1) (x : Spatial) :
    LocalVector X.fields (columnBall e r x) true X.fields.vacuum
      ((S.rescale e).spatialSpec.U x ((X.action.motion (V.turn u b)).W v))
      ((S.rescale e).spatialSpec.U x ((X.action.motion (V.turn u b)).W w)) :=
  X.local_column (X.local_rotation _ (X.action.turn_isometry _ (V.rotates u b hu))
    (fun _ => rfl) h) x

include V in
theorem CapLift.vacuum (h : LocalVector X.fields (columnBall e r 0) true X.fields.vacuum v w) :
    Nonempty (VacuumOrbit (S.rescale e).spatialSpec (6*r) v w) := by
  refine ⟨{
    V := fun u b => (X.action.motion (V.turn u b)).W
    unit := fun z => by rw [V.origin,X.action.one]
    strong := fun z => (X.action.continuous z).continuousAt.comp V.cont
    cov := fun u b hu K hk => V.measure e u b hu v K hk
    far := ?_
  }⟩
  intro u b hu u' b' hu' x y hd
  exact (V.reading e X h u b hu x).anti (V.reading e X h u' b' hu' y)
    (columnBall_apart e r hd)

#print axioms XuGap.CapLift.measure
#print axioms XuGap.CapLift.reading
#print axioms XuGap.CapLift.vacuum

end XuGap
