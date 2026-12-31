import SorClaim
import PmtClaim

/-!
# Two and four smooth readings of the selected Schwinger functional
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SmoothProfiles

open SectorMoments
open PointProfiles (Scales source Close)
variable {S : Schwinger} {o : Ops} {n m : ℕ} {w : Window}

def SmearClaim : Prop :=
  ∀ {M : Mixture} {S : Schwinger} {G : Points} {o : Ops}, PointClauses S G o → Built S G o M →
    ∀ {m w} (P : Fin m → Probe w), ∃ (g : Fin m → Test) (h : ℝ → Fin m → Test),
      (∀ r > 0, ∀ j x, h r j (r • x) = g j x) ∧
      (∀ r > 0, ∀ j, ∫ x, h r j x = 0) ∧
      ∀ r > 0, ∀ W V : Label,
        SectorMoments.gram (whole M.T) (h r) (M.read W) (M.read V) = twoTest S o P r W V ∧
        ∀ d > w.hi, ∀ ε : ℝ,
          (fourTest S o P r d W V).re - ‖twoTest S o P r W V‖ ^ 2 < ε →
          ∃ f, UnitMass f ∧ varianceBound M.T (h r) (M.read W) (M.read V) f < ε

def secondReading (S : Schwinger) (o : Ops) (P : Fin m → Probe w) (s : Scales n)
    (i j : Width n) (q : ℕ) : ℂ :=
  twoTest S o P (s.r q) (source s q i) (source s q j)

def fourthReading (S : Schwinger) (o : Ops) (P : Fin m → Probe w) (s : Scales n)
    (i j : Width n) (d : ℝ) (q : ℕ) : ℝ :=
  (fourTest S o P (s.r q) (w.hi + d) (source s q i) (source s q j)).re

def Measurements (S : Schwinger) (o : Ops) : Prop :=
  ∀ n, ∃ (m : ℕ) (w : Window) (P : Fin m → Probe w) (s : Scales n) (A : Width n → Width n → ℂ),
    Counts n A ∧ ∀ i j,
      Tendsto (secondReading S o P s i j) atTop (𝓝 (A i j)) ∧
      Close (fourthReading S o P s i j) (A i j)

def SectorClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → Chosen P E →
    (∀ s, Measurements s.S (E.o s)) → SectorFreeLimit P

def Comparison (S : Schwinger) (o : Ops) : Prop :=
  ∀ n, ∃ (m : ℕ) (w : Window) (P : Fin m → Probe w) (s : Scales n) (A : Width n → Width n → ℂ),
    Counts n A ∧
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (R : HeatLimit.Reference H) (K : ℝ → Test), Recon.IsHeat K ∧
    ∀ i j, Tendsto (secondReading S o P s i j) atTop (𝓝 (A i j)) ∧
      ∃ y : H, ⟪R.Ω,y⟫_ℂ = A i j ∧
      ∀ k : ℕ, HeatLimit.Upper (fourthReading S o P s i j ((k:ℝ)+1)) (HeatLimit.level R K y k)

def ComparisonClaim : Prop :=
  ∀ {S : Schwinger} {o : Ops}, Comparison S o → Measurements S o

#print axioms SmoothProfiles.SmearClaim
#print axioms SmoothProfiles.secondReading
#print axioms SmoothProfiles.fourthReading
#print axioms SmoothProfiles.Measurements
#print axioms SmoothProfiles.SectorClaim
#print axioms SmoothProfiles.Comparison
#print axioms SmoothProfiles.ComparisonClaim
end SmoothProfiles
