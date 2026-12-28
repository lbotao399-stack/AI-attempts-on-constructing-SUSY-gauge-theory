import XuGap.OrderedOPE

/-!
# The two displaced words in a fixed spin frame

The even primitive uses an antisymmetric difference and a sum
of two ordered odd products with the same radial truncation.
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

def WilsonTable.curlField (Y : SpecialTensor R) (A : AngleModes ρ G E)
    (O : WilsonTable E V) (s : V) (u : WeylPair) (f : E) (r : Fin O.n) :=
  O.front A (Y.velocity u) s f r - O.rear A (Y.velocity u) s f r +
  (O.front A (F.covector (conj u)) (F.rayCurrent u) f r +
    O.rear A (F.covector (conj u)) (F.rayCurrent u) f r)

include d in
def OrderedOPE.primitive (u : WeylPair) : TestExpansion P₀ (A.angularM L Y s u) where
  n := O.n
  c := radialSeries O.c
  op := O.curlField Y A s u
  rem f k := by
    have h := ((d.curl u).diff k f).add ((d.two u).sum k f)
    simp only [ProbeSeries,pairDiff,pairSum,Finset.sum_add_distrib] at h
    simp only [AngleModes.angularM,pairCurl,Finset.sum_add_distrib]
    exact h

variable (tr : AngularTranslation ρ G F L)

include p₀ src d hu tr in
def OrderedOPE.motion := p₀.motion A Y src hu tr d.vector (d.current u) (d.primitive u)

include p₀ src d hu in
def OrderedOPE.mean := p₀.mean src hu d.average (d.component u)

theorem OrderedOPE.primitive_field (f : E) (r : Fin O.n) :
    (d.primitive u).word.field f r = O.curlField Y A s u f r := rfl

#print axioms XuGap.OrderedOPE.primitive_field

end XuGap
