import SliClaim
import LatticeDag.FreeLevel
import LatticeDag.Charges

/-!
# Original Schwinger readings of time-ordered scaled tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SmoothProfiles

open Recon PointProfiles
variable {κ : ℝ → Test} {r d : ℝ} {m : ℕ}
variable {w : Window}

def move (r d : ℝ) (h : Test) : Test :=
  Charges.dilate r (PointProfiles.shift (d • e0) h)

def twice (r : ℝ) (f : Probe w) : Fin 2 → Test :=
  ![move r 0 (FieldNodes.theta f.f),move r 0 f.f]

def timesFour (r d : ℝ) (f g : Probe w) : Fin 4 → Test :=
  ![move r (-d) (FieldNodes.theta f.f),move r (-d) f.f,
    move r d (FieldNodes.theta g.f),move r d g.f]

def twoTest (S : Schwinger) (o : Ops) (P : Fin m → Probe w) (r : ℝ) (W V : Label) : ℂ :=
  ∑ j, S 2 (pairLabels o W V) (twice r (P j))

def fourTest (S : Schwinger) (o : Ops) (P : Fin m → Probe w) (r d : ℝ)
    (W V : Label) : ℂ :=
  ∑ j, ∑ k, S 4 (PointProfiles.labels o (pairLabels o W V) (pairLabels o W V))
    (timesFour r d (P j) (P k))

def OrderedClaim : Prop :=
  ∀ {w : Window} {r d : ℝ}, 0 < r → w.hi < d → ∀ f g : Probe w,
    TimeOrdered (twice r f) ∧ TimeOrdered (timesFour r d f g)

def ReadingClaim : Prop :=
  ∀ {S : Schwinger} {G : Points} {o : Ops}, PointClauses S G o →
    ∀ {m w} (P : Fin m → Probe w) {r d : ℝ}, 0 < r → w.hi < d → ∀ W V : Label,
    twoTest S o P r W V = duo G o P r W V ∧
    fourTest S o P r d W V = quartet G o P r d W V

#print axioms SmoothProfiles.move
#print axioms SmoothProfiles.twice
#print axioms SmoothProfiles.timesFour
#print axioms SmoothProfiles.twoTest
#print axioms SmoothProfiles.fourTest
#print axioms SmoothProfiles.OrderedClaim
#print axioms SmoothProfiles.ReadingClaim
end SmoothProfiles
