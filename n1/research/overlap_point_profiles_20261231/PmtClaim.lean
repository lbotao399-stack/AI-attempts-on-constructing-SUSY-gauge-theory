import PtwoClaim
import ThrClaim

/-!
# Short-distance input on the Euclidean point function alone
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace PointProfiles

open SectorMoments
variable {G : Points} {o : Ops} {n m p : ℕ}

structure Scales (n : ℕ) where
  r : ℕ → ℝ
  change : ℕ → Label.dim n →ₗ[ℂ] Label.dim n
  pos : ∀ q, 0 < r q
  zero : Tendsto r atTop (𝓝 0)
  size : CanonicalSize r change

def source (s : Scales n) (q : ℕ) (i : Width n) : Label :=
  s.change q (SectorMoments.labels n i)

def secondReading (G : Points) (o : Ops) (P : Probes m p) (s : Scales n)
    (i j : Width n) (q : ℕ) : ℂ :=
  two G o P (s.r q) (source s q i) (source s q j)

def fourthReading (G : Points) (o : Ops) (P : Probes m p) (s : Scales n)
    (i j : Width n) (d : ℝ) (q : ℕ) : ℝ :=
  (squareTable G o P (s.r q) d (source s q i) (source s q j)).re

def Close (f : ℝ → ℕ → ℝ) (z : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d > 0, ∀ᶠ q in atTop, f d q < ‖z‖ ^ 2 + ε

def Measurements (G : Points) (o : Ops) : Prop :=
  ∀ n, ∃ (m p : ℕ) (P : Probes m p) (s : Scales n) (A : Width n → Width n → ℂ),
    Counts n A ∧ ∀ i j,
      Tendsto (secondReading G o P s i j) atTop (𝓝 (A i j)) ∧
      Close (fourthReading G o P s i j) (A i j)

def SectorClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → Chosen P E →
    (∀ s, Measurements (E.G s) (E.o s)) → SectorFreeLimit P

def Comparison (G : Points) (o : Ops) : Prop :=
  ∀ n, ∃ (m p : ℕ) (P : Probes m p) (s : Scales n) (A : Width n → Width n → ℂ),
    Counts n A ∧
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (R : HeatLimit.Reference H) (K : ℝ → Test), Recon.IsHeat K ∧
    ∀ i j, Tendsto (secondReading G o P s i j) atTop (𝓝 (A i j)) ∧
      ∃ y : H, ⟪R.Ω,y⟫_ℂ = A i j ∧
      ∀ k : ℕ, HeatLimit.Upper (fourthReading G o P s i j ((k:ℝ)+1)) (HeatLimit.level R K y k)

def ComparisonClaim : Prop :=
  ∀ {G : Points} {o : Ops}, Comparison G o → Measurements G o

#print axioms PointProfiles.Scales
#print axioms PointProfiles.source
#print axioms PointProfiles.secondReading
#print axioms PointProfiles.fourthReading
#print axioms PointProfiles.Close
#print axioms PointProfiles.Measurements
#print axioms PointProfiles.SectorClaim
#print axioms PointProfiles.Comparison
#print axioms PointProfiles.ComparisonClaim
end PointProfiles
