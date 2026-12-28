import XuGap.CollisionList

/-!
# Build the common ordered expansion from the finite list of Cartesian moments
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
    {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V}
attribute [local instance] sphere_compact
variable {G : SphereFlows PlanePair} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A : AngleModes ρ G E)
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} (Y : SpecialTensor R) (src : ScalarSource C s l)
    (T₀ : SeparatedTests P P₀ A₀) (hu : spinRay u 0 = 1)
variable {A} {m : ℕ} {W : PointRotation (F.rightHook.q (spinUnit 1))}
variable {O : WilsonTable E V} (a₀ : ModePolynomial A)
    (axes : G.coordinate)

variable {Y a₀}

include axes in
theorem onAxes.weighted {ξ : Momentum → V}
    (h : onAxes (SiteData.moments P₀ A₀ a₀ O true) ξ v) :
    Bilateral A O P₀ A₀.angular ξ v :=
  ⟨fun j => (h j).1.weighted axes,fun j => (h j).2.weighted axes⟩

include axes in
theorem CollisionList.ordered
    (h : CollisionList Y s (SiteData.moments P₀ A₀ a₀ O)) :
    OrderedOPE Y A O P₀ A₀.angular s where
  scalar := h.scalar.weak
  slots u i := ⟨(h.slots u i).1.weak,(h.slots u i).2.weak⟩
  light u := ⟨(h.light u).1.weak,(h.light u).2.weak⟩
  gradient z := (h.gradient z).weighted axes
  curl u := (h.curl u).weighted axes
  two u := (h.two u).weighted axes

#print axioms XuGap.onAxes.weighted
#print axioms XuGap.CollisionList.ordered

end XuGap
