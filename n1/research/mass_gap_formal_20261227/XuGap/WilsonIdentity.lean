import XuGap.WilsonInsertion

/-!
# The SU(2) chiral relation on the angular mean of the Wilson table

In the two-site case the scalar at collision is formed by applying
the common finite part to the constant harmonic coefficient. Its
chiral relation and the nonzero condensate are physical inputs.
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
variable (r)
variable (T : CapLift Z.action)
variable (h : R.Weights) {ω : UnitSphere₃}
    (hw : ω.val 0 = 0) (hp : ⟪ω.val,spinRay u⟫_ℝ = 0)
variable {c : FinitePart}

def WilsonTable.collision (O : WilsonTable E V) (c : FinitePart) (s : V) :=
  ∑ j, c.value (O.c j) • O.op j (1,0) s s

structure WilsonIdentity (R : PointLorentz C B) (O : WilsonTable E V)
    (c : FinitePart) (s l : V) where
  source : ScalarSource C s l
  scalar : ∀ g, R.act g s = s
  unit : ∀ g, R.act g l = l
  Y : V
  relation : O.collision c s - (C.mean s)^2 • l = F.rightHook.q (spinUnit 1) Y
  nonzero : (C.mean s)^2 ≠ 0

variable (X : WilsonIdentity R O c s l)

theorem OrderedOPE.collision (c : FinitePart) :
    d.average.word.part c () = O.collision c s := rfl

include X H₀ in
def WilsonIdentity.chiral (D : LeftCasimir P W) : ChiralProduct P W s l d.average.word c where
  src := X.source
  scalar := X.scalar
  unit := X.unit
  mean := H₀.insertion X.source d X.scalar D
  Y := X.Y
  relation := X.relation
  nonzero := X.nonzero

#print axioms XuGap.OrderedOPE.collision

end XuGap
