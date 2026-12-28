import XuGap.WilsonSlot

/-!
# Mean insertion from the finite covariant expansion

The two components found by the separated charge Ward law
have exactly the polarized scalar coefficients at every radius.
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
variable (O : WilsonTable E V)
variable {A O Y} (d : OrderedOPE Y A O P₀ L s)
variable (tr : AngularTranslation ρ G F L)
variable {W : PointRotation (F.rightHook.q (spinUnit 1))}
    {K : OrbitalLift A B} {D : LeftCasimir P W} {r : RestAxes B u}
    {j : Fin O.n} {g : Λ} {b₀ c₀ : ℂ} {ξ : Momentum → V}
variable (H₀ : WilsonAction P W K O) (hs : ∀ g, R.act g s = s)
    (hl : ∀ g, R.act g l = l)

include src d H₀ hs in
def WilsonAction.insertion (D : LeftCasimir P W) : MeanInsertion P W s d.average.word where
  coeff := O.slot s
  scalar := Eventually.of_forall fun t => by
    rw [O.slot_apply,two_smul]
    simp only [WilsonTable.both,smul_add,Finset.sum_add_distrib]
    rfl
  parity := Eventually.of_forall fun _ => H₀.sign src
  rotate := Eventually.of_forall fun _ => H₀.group hs
  cartan := Eventually.of_forall fun _ => H₀.generator hs D

include src d H₀ hs in
theorem WilsonAction.reads (D : LeftCasimir P W) :
    (H₀.insertion src d hs D).reads (d.mean src p₀ hu) := by
  apply p₀.reads
  intro i
  exact Eventually.of_forall fun t => (O.slot_apply _ _ _).symm

include d in
theorem OrderedOPE.read_ray (ω : UnitSphere₃) (u : WeylPair) (t : ℝ) :
    O.slot s t (F.rayCurrent u) + (d.current u).word.localSum (A.eval ω) t =
    O.value (F.rayCurrent u) s (1,A.eval ω) t + O.value s (F.rayCurrent u) (1,A.eval ω) t := by
  rw [O.slot_apply]
  exact (d.light u).1.restriction (d.light u).2 ω t

#print axioms XuGap.WilsonAction.reads
#print axioms XuGap.OrderedOPE.read_ray

end XuGap
