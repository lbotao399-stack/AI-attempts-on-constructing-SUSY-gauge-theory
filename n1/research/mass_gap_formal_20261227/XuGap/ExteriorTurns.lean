import XuGap.PoleSpin
import XuGap.PolePower
import XuGap.CollisionWindow

/-!
# Covariance of exterior probes at the reference separation

The pullbacks concern the original one and two insertions. The finite
input action and covariance of the coefficient sum follow separately.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}
variable (D : TensorLaw P B₀)
variable {m d : ℕ} {A : TensorWindow B₀ m}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
attribute [local instance] poleAngles_compact
variable {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V}
    {T : PolynomialRows V d m} {Y : SpecialTensor R} {s : V}

structure ExteriorTurns (R : PointLorentz C B) (B₀ : TensorBasis V)
    (P₀ : Separated I V) (A₀ : SiteData I V) where
  pull : I → PoleAngles → I
  one : ∀ k a v, P₀.eval k (R.poleSpin B₀ a v) = P₀.eval (pull k a) v
  two : ∀ k a t, Real.exp (-t)/2 < A₀.radius k → Real.exp (-t)/2 < A₀.radius (pull k a) →
    ∀ v w, A₀.obs k (relativeSite t (B.poleTurn a timePole.val))
      (R.poleSpin B₀ a v) (R.poleSpin B₀ a w) =
      A₀.obs (pull k a) (relativeSite t timePole.val) v w

def ExteriorTurns.orbit (L : ExteriorTurns R B₀ P₀ A₀) (D : TensorLaw P B₀)
    (A : TensorWindow B₀ m) : PoleOrbit A.read P₀ A₀ PoleAngles where
  turn := B.poleTurn
  onto := B.pole_onto
  spin := R.poleSpin B₀
  finite := D.pole_finite
  slots a := A.compress (R.poleSpin B₀ a).toLinearMap
  read := D.pole_read A
  pull := L.pull
  one := L.one
  two := L.two

variable (L : ExteriorTurns R B₀ P₀ A₀)

theorem EuclideanRows.compatible (c : EuclideanRows P A T) :
    (L.orbit D A).compatible T := c.pole

theorem CollisionList.combine {p q r : Bool → V → V → Prop} (a : CollisionList Y s p)
    (b : CollisionList Y s q) (h : ∀ t v w, p t v w → q t v w → r t v w) :
    CollisionList Y s r := by
  have f {t v w} (x : onBoth (p t) v w) (y : onBoth (q t) v w) : onBoth (r t) v w :=
    ⟨h _ _ _ x.1 y.1,h _ _ _ x.2 y.2⟩
  exact ⟨h _ _ _ a.scalar b.scalar,fun u i => f (a.slots u i) (b.slots u i),
    fun u => f (a.light u) (b.light u),fun u i => f (a.gradient u i) (b.gradient u i),
    fun u i => f (a.curl u i) (b.curl u i),fun u i => f (a.two u i) (b.two u i)⟩

#print axioms XuGap.EuclideanRows.compatible
#print axioms XuGap.CollisionList.combine

end XuGap
