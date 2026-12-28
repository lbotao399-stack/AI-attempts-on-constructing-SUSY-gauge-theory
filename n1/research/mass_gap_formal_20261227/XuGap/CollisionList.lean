import XuGap.SeparatedGap
import XuGap.IntegratedError

/-!
# The collision list for a common Euclidean truncation

Use both orders for distinct insertions. The bit records whether
the physical displacement contributes a factor of the radius.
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


def onBoth (p : V → V → Prop) (v w : V) := p v w ∧ p w v

def onAxes (p : V → V → Prop) (ξ : Momentum → V) (w : V) :=
  ∀ j, onBoth p (ξ (euclidAxis j)) w

structure CollisionList (Y : SpecialTensor R) (s : V) (p : Bool → V → V → Prop) : Prop where
  scalar : p false s s
  slots : ∀ u i, onBoth (p false) s (F.slotA (conj u) i (conj u))
  light : ∀ u, onBoth (p false) s (F.rayCurrent u)
  gradient : ∀ z, onAxes (p true) (F.covector z) s
  curl : ∀ u, onAxes (p true) (Y.velocity u) s
  two : ∀ u, onAxes (p true) (F.covector (conj u)) (F.rayCurrent u)

variable {Y} {p p' : Bool → V → V → Prop}

theorem CollisionList.map (c₀ : CollisionList Y s p) (e : ∀ b v w, p b v w → p' b v w) :
    CollisionList Y s p' := by
  have f {b v w} (d : onBoth (p b) v w) : onBoth (p' b) v w :=
    ⟨e _ _ _ d.1,e _ _ _ d.2⟩
  exact ⟨e _ _ _ c₀.scalar,fun u i => f (c₀.slots u i),fun u => f (c₀.light u),
    fun z j => f (c₀.gradient z j),fun u j => f (c₀.curl u j),fun u j => f (c₀.two u j)⟩

theorem CollisionList.moments
    (e : CollisionList Y s (SiteData.powerError P₀ A₀ A O)) :
    CollisionList Y s (SiteData.moments P₀ A₀ a₀ O) :=
  e.map (fun _ _ _ h => h.moments a₀)

#print axioms XuGap.CollisionList.map
#print axioms XuGap.CollisionList.moments

end XuGap
