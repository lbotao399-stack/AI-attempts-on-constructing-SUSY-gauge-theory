import LvcClaim

/-!
# Two- and four-insertion sums for the level fields
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace LevelReadings

open SmoothProfiles
open scoped BigOperators
open Function
variable {r d : ℝ} {w : Window} {m n k : ℕ}
variable {S : Schwinger} {G : Points} {o : Ops}

def pairTests (r : ℝ) (f : Probe w) : Fin 2 → Test :=
  ![move r 0 f.f,move r 0 f.f]

def fourTests (r d : ℝ) (f g : Probe w) : Fin 4 → Test :=
  ![move r d f.f,move r (-d) f.f,move r (-d) g.f,move r d g.f]

def twoLevel (S : Schwinger) (o : Ops) (P : Fin m → Probe w) (r : ℝ)
    (T : Components n) (W V : Label.dim n) : ℂ :=
  ∑ j, words S o T ![true,false] ![W,V] (pairTests r (P j))

def fourLevel (S : Schwinger) (o : Ops) (P : Fin m → Probe w) (r d : ℝ)
    (T : Components n) (W V : Label.dim n) : ℂ :=
  ∑ j, ∑ l, words S o T ![true,false,true,false] ![V,W,W,V] (fourTests r d (P j) (P l))

def PairClaim : Prop :=
  ∀ {S : Schwinger} {G : Points} {o : Ops}, PointClauses S G o → ReflectionClauses S G o →
    DerivativeClause G o → ∀ {m n : ℕ} {w : Window} (T : Components n) (W V : Label.dim n)
    (P : Fin m → Probe w) {r : ℝ}, 0 < r →
      twoTest S o P r (oneLabel o T W) (oneLabel o T V) = twoLevel S o P r T W V

def FourClaim : Prop :=
  ∀ {S : Schwinger} {G : Points} {o : Ops}, PointClauses S G o → ReflectionClauses S G o →
    DerivativeClause G o → ∀ {m n : ℕ} {w : Window} (T : Components n) (W V : Label.dim n)
    (P : Fin m → Probe w) {r d : ℝ}, 0 < r → w.hi < d →
      fourTest S o P r d (oneLabel o T W) (oneLabel o T V) = fourLevel S o P r d T W V

#print axioms LevelReadings.pairTests
#print axioms LevelReadings.fourTests
#print axioms LevelReadings.twoLevel
#print axioms LevelReadings.fourLevel
#print axioms LevelReadings.PairClaim
#print axioms LevelReadings.FourClaim
end LevelReadings
