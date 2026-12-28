import XuGap.MeanInsertion

/-!
# The collision weights follow from covariance of one scalar insertion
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
variable {P : PointParity R} {W : PointRotation (F.rightHook.q (spinUnit 1))}
  (h : R.Weights) {D : LeftCasimir P W}
variable (A : DottedContent D)
variable {I : Type} {P₀ : Separated I V} {Φ : AngularWord P₀ Unit} {L : FinitePart}
    {a₀ : MeanWard F u Φ}
variable {M : MeanInsertion P W s Φ} (k : M.reads a₀)

include k in
theorem MeanInsertion.reads.left (a : LeftCurrent W) :
    MeanCovariant a₀.U u (r.cartan R W).act (1/2) := by
  filter_upwards [k,M.rotate,M.cartan] with t ht e f
  rw [ht]
  apply R.injective r.rot
  rw [r.act_cartan,e,r.current,f,a.ray,map_smul,map_smul,e,r.current]

include k in
theorem MeanInsertion.reads.odd : MeanCovariant a₀.U u P.sign (-1) := by
  filter_upwards [k,M.parity] with t ht e
  rw [ht,e,P.current,map_neg,neg_one_smul]

include k in
theorem MeanInsertion.reads.weight (y : ℝ) :
    MeanCovariant a₀.U u (r.localAct R y) (Real.exp (y*(3/2))) := by
  filter_upwards [k,M.rotate] with t ht e
  have a (v : V) : R.pull y (M.coeff t v) = M.coeff t (R.pull y v) := e _ _
  rw [ht]
  apply R.injective r.rot
  rw [r.apply_local,e,r.current,a,R.pull_current,map_smul,map_smul,e,r.current]

#print axioms XuGap.MeanInsertion.reads.left
#print axioms XuGap.MeanInsertion.reads.odd
#print axioms XuGap.MeanInsertion.reads.weight

end XuGap
