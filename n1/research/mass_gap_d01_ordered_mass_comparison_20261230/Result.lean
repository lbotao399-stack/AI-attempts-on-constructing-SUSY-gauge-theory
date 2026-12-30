import OrderedMass.Stencil
import OrderedMass.Assemble

/-! Full statement, with the physical estimates and the fallback map visible as hypotheses. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
open LatticeDag.Ordered
variable {P : Programme} {D : Notes P.tr} {o : Fields P} {z : Subtraction}

theorem ordered_and_plain (h : Stencils D o z)
    (hz : ContactIsLower (tr := massless P.tr) D.G D.R D.z (atZero o.R0) o.z0) :
    MassComparisonO o.R o.z (o.notes D) ∧ Contact D o ∧
    MassComparison P.R (tiedScalar P.R D) D :=
  together (source_pair h.paired hz)

def Claim : Prop :=
  (∀ (tr : Trajectory) (R : Renormalization tr) (z : Subtraction) (D : Notes tr),
    BallInput R z D → MassComparisonO R z D) ∧
  (∀ (P : Programme) (D : Notes P.tr) (o : Fields P) (z : Subtraction),
    Stencils D o z →
    ContactIsLower (tr := massless P.tr) D.G D.R D.z (atZero o.R0) o.z0 →
    MassComparisonO o.R o.z (o.notes D) ∧ Contact D o ∧ MassComparison P.R (tiedScalar P.R D) D) ∧
  (∀ (tr : Trajectory) (F : Correction), LocalBounds tr F →
    ∀ (S : Renormalization tr) (D : ℕ → ℕ), ∃ R : Renormalization tr, ∃ T : ℕ → ℕ,
      (∀ i, D i ≤ T i) ∧ (∀ i N, R.ren i N = if T i ≤ N then F i N else S.ren i N) ∧
      ∀ i, ∀ᶠ N in atTop, R.ren i N = F i N)

theorem verified : Claim :=
  ⟨fun _ _ _ _ => ordered_mass, fun _ _ _ _ => ordered_and_plain,
    fun _ _ => uniform_renormalization⟩

#print axioms OrderedMass.ordered_and_plain
#print axioms OrderedMass.Claim
#print axioms OrderedMass.verified

end OrderedMass
end
