import XuGap.Bilateral

/-!
# The list of ordered products used in the spherical argument

A common truncation for the spin components, the two scalar
insertions and the two kinds of displaced field suffices.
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

def PointMultiplet.covector (F : PointMultiplet Z.fields.susy V τ)
    (z : WeylPair) (w : Momentum) := F.oneForm w z

structure OrderedOPE (Y : SpecialTensor R) (A : AngleModes ρ G E) (O : WilsonTable E V)
    (P₀ : Separated I V) (L : I → ℝ → SpherePair V) (s : V) : Prop where
  scalar : O.weak A P₀ L s s
  slots : ∀ (u : WeylPair) i, O.weak A P₀ L s (F.slotA (conj u) i (conj u)) ∧
    O.weak A P₀ L (F.slotA (conj u) i (conj u)) s
  light : ∀ u, O.weak A P₀ L s (F.rayCurrent u) ∧ O.weak A P₀ L (F.rayCurrent u) s
  gradient : ∀ z, Bilateral A O P₀ L (F.covector z) s
  curl : ∀ u, Bilateral A O P₀ L (Y.velocity u) s
  two : ∀ u, Bilateral A O P₀ L (F.covector (conj u)) (F.rayCurrent u)

variable {A O Y} (d : OrderedOPE Y A O P₀ L s)

include d in
def OrderedOPE.average := d.scalar.scalar

include d in
def OrderedOPE.component (u : WeylPair) (i : Fin 2) :=
  (d.slots u i).1.insertion (d.slots u i).2

include d in
def OrderedOPE.current (u : WeylPair) := (d.light u).1.wave (d.light u).2

include d in
def OrderedOPE.vector : TestExpansion P₀ (A.angularN L F s) where
  n := O.n
  c := radialSeries O.c
  op x r := O.front A (F.covector x.2) s x.1 r - O.rear A (F.covector x.2) s x.1 r
  rem x i := (d.gradient x.2).diff i x.1

include d in
theorem OrderedOPE.linear_read (k : I) (f : E) :
    d.vector.word.test (f,z) k t = A.gradient L F s f k t z :=
  A.column_read _ _

#print axioms XuGap.OrderedOPE.linear_read

end XuGap
