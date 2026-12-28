import XuGap.MeanTensorRead

/-!
# The two-color local identity at the scalar mean

Only the reference charge enters the given local equation. The
right-hand side need not already have a homogeneous primitive.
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

structure ChiralProduct (P : PointParity R)
    (W : PointRotation (F.rightHook.q (spinUnit 1))) (s l : V)
    (Φ : AngularWord P₀ Unit) (L : FinitePart) where
  src : ScalarSource C s l
  scalar : ∀ g, R.act g s = s
  unit : ∀ g, R.act g l = l
  mean : MeanInsertion P W s Φ
  Y : V
  relation : Φ.part L () - (C.mean s)^2 • l = F.rightHook.q (spinUnit 1) Y
  nonzero : (C.mean s)^2 ≠ 0

variable (X : ChiralProduct P W s l Φ L)

include X in
theorem ChiralProduct.one : InvariantScalar P l :=
  ⟨P.project_label X.src.identity.1,X.unit⟩

include X in
theorem ChiralProduct.average : InvariantScalar P (Φ.part L ()) :=
  X.mean.fixed ⟨P.project_label X.src.scalar.1,X.scalar⟩ _

def ChiralProduct.root : ScalarRoot C s l L (A.spin h) Φ where
  Y := X.Y
  reference := rfl
  relation := X.relation
  nonzero := X.nonzero
  target := D.fix h (X.average.sub X.one _)

theorem ChiralProduct.frame (a : LeftCurrent W) (k : X.mean.reads a₀) :
    CollisionSpin (X.root h A) a₀ (A.frame r h) (r.pointBoost P h) (r.cartan R W) := by
  refine ⟨?_,k.left r a,k.odd,k.weight r,A.scalar r h,A.odd r h,A.half r h,
    r.cartan_derivative R W D.cartan,P.vector _,r.local_direction R⟩
  intro v hv
  simp only [mem_insert_iff,mem_singleton_iff] at hv
  rcases hv with rfl|rfl
  · exact A.fixed r h X.average
  exact A.fixed r h X.one

#print axioms XuGap.ChiralProduct.one
#print axioms XuGap.ChiralProduct.average
#print axioms XuGap.ChiralProduct.frame

end XuGap
