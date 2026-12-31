import LvbClaim

/-!
# Before selecting any finite list, compare only single profiles and pairs of profiles
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace LocalVacuumTests

open SmoothProfiles LevelReadings VacuumTestsFree
open Function
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window} {O : Set E4} {x y : E4}
open PointProfiles Recon
variable {R : Reference} {J : Label.dim n →ₗ[ℂ] Label}
variable {d : ℕ}
open SectorMoments (Width)
open HeatLimit (Upper)
variable {a : Levels n}

def twoAt (S : Schwinger) (o : Ops) (a : Levels n) (W V : Label.dim n) (f : Probe w)
    (q : ℕ) : ℂ :=
  words S o (a.T q) ![true,false] ![W,V] (pairTests (a.r q) f)

def twoRef (R : Reference) (J : Label.dim n →ₗ[ℂ] Label)
    (W V : Label.dim n) (f : Probe w) : ℂ :=
  R.S 2 (pairLabels R.o (J W) (J V)) (twice 1 f)

def fourAt (S : Schwinger) (o : Ops) (a : Levels n) (W V : Label.dim n)
    (k : ℕ) (f g : Probe w) (q : ℕ) : ℂ :=
  words S o (a.T q) ![true,false,true,false] ![V,W,W,V]
    (fourTests (a.r q) (w.hi + ((k:ℝ)+1)) f g)

def fourRef (R : Reference) (J : Label.dim n →ₗ[ℂ] Label)
    (W V : Label.dim n) (k : ℕ) (f g : Probe w) : ℂ :=
  R.S 4 (PointProfiles.labels R.o (pairLabels R.o (J W) (J V)) (pairLabels R.o (J W) (J V)))
    (timesFour 1 (w.hi + ((k:ℝ)+1)) f g)

def Compare (S : Schwinger) (o : Ops) (a : Levels n) (R : Reference)
    (J : Label.dim n →ₗ[ℂ] Label) (O : Set E4) (w : Window) (d : ℕ) : Prop :=
  ∀ i j : Width n, let W := SectorMoments.labels n i; let V := SectorMoments.labels n j
  ∀ f : Probe w, Admissible O d f →
    Tendsto (twoAt S o a W V f) atTop (𝓝 (twoRef R J W V f)) ∧
    ∀ k : ℕ, ∀ g : Probe w, Admissible O d g →
      Upper (fun q => (fourAt S o a W V k f g q).re) (fourRef R J W V k f g).re

def LocalLimits (S : Schwinger) (o : Ops) : Prop :=
  ∀ n, ∃ (a : Levels n) (R : Reference) (J : Label.dim n →ₗ[ℂ] Label)
    (O : Set E4) (w : Window) (d : ℕ),
    IsOpen O ∧ O.Nonempty ∧ O ⊆ inside w ∧ ModelsFree R J ∧ Compare S o a R J O w d

def LocalFixedClaim : Prop :=
  ∀ {S : Schwinger} {o : Ops}, LocalLimits S o → FixedTests S o

def LocalSectorClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → Chosen P E →
    (∀ s : Selection P.R, LocalLimits s.S (E.o s)) → SectorFreeLimit P

#print axioms LocalVacuumTests.twoAt
#print axioms LocalVacuumTests.twoRef
#print axioms LocalVacuumTests.fourAt
#print axioms LocalVacuumTests.fourRef
#print axioms LocalVacuumTests.Compare
#print axioms LocalVacuumTests.LocalLimits
#print axioms LocalVacuumTests.LocalFixedClaim
#print axioms LocalVacuumTests.LocalSectorClaim
end LocalVacuumTests
