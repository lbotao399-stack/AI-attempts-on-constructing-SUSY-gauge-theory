import XuGap.SiteWard
import XuGap.SiteSum
import XuGap.SiteMotion
import XuGap.FourProbes

/-!
# Separated Euclidean test functions supply all angular Ward operations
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

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R}
variable {A₀ : SiteData I V} {α : Type} (G : SphereFlows α) (ρ : SphereLaw)

structure SeparatedTests (P : PointParity R) (P₀ : Separated I V)
    (A₀ : SiteData I V) where
  sums : SiteSum P₀ A₀
  undotted : ∀ i, SiteWard P₀ A₀ (F.Q i) P.sign
  dotted : ∀ i, SiteWard P₀ A₀ (F.bar i) P.sign
  position : A₀.positionLaw (fun j => F.vectorEnd (euclidAxis j))

variable (T₀ : SeparatedTests P P₀ A₀)

def SeparatedTests.probes : FourProbes P P₀ A₀.angular where
  sum := T₀.sums.probes
  undotted i := (T₀.undotted i).transfer
  dotted i := (T₀.dotted i).transfer

def SeparatedTests.ward : ProbeWard P P₀ A₀.angular := T₀.probes.complete

include T₀ in
theorem SeparatedTests.translation : AngularTranslation ρ G F A₀.angular := by
  intro k
  filter_upwards [eventually_radial (A₀.pos k)] with t ht
  exact T₀.position.turn G ρ k ht

#print axioms XuGap.SeparatedTests.translation

end XuGap
