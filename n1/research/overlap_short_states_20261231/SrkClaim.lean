import SrsClaim
import SrbClaim

/-!
# Quantitative nondegeneracy at one cutoff and unbounded dimension
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ShortSchedule

open MeanScaling SmoothProfiles LevelReadings
variable {m n : ℕ} {S : Schwinger} {G : Points} {o : Ops} {r x : ℕ → ℝ}

variable {T : ℕ → Components n} {V : Fin m → Label.dim n} {f : Fin m → PositiveTest}
variable {B : Matrix (Fin m) (Fin m) ℂ}

def Approximates (S : Schwinger) (o : Ops) (x r : ℕ → ℝ) (T : ℕ → Components n)
    (V : Fin m → Label.dim n) (f : Fin m → PositiveTest)
    (B : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ i j, Accurate x (fun q => mixed S o (T q) (r q) (V i) (V j) (f i).f (f j).f) (B i j)

def Minor (S : Schwinger) (o : Ops) (m : ℕ) : Prop :=
  ∃ (n : ℕ) (x r : ℕ → ℝ) (T : ℕ → Components n) (V : Fin m → Label.dim n)
    (f : Fin m → PositiveTest) (B : Matrix (Fin m) (Fin m) ℂ),
    Schedule x r ∧ B.det ≠ 0 ∧ Approximates S o x r T V f B

def LowerClaim : Prop :=
  ∀ {S : Schwinger} {G : Points} {o : Ops}, PointClauses S G o → DerivativeClause G o →
    ReflectionClauses S G o → ∀ {m n : ℕ} {x r : ℕ → ℝ} {T : ℕ → Components n}
      {V : Fin m → Label.dim n} {f : Fin m → PositiveTest}
      {B : Matrix (Fin m) (Fin m) ℂ},
    Schedule x r → B.det ≠ 0 → Approximates S o x r T V f B →
    ∀ᶠ q in atTop, ∀ K : Space S o,
      ‖B.det‖ / 2 < ‖(gram (scaledStates K (T q) (r q) V f)).det‖ ∧
      LinearIndependent ℂ (scaledStates K (T q) (r q) V f)

def InfiniteClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → ∀ s : Selection P.R,
    (∀ m, Minor s.S (E.o s) m) →
    Nonempty (Space s.S (E.o s)) ∧ ∀ K : Space s.S (E.o s), ¬FiniteDimensional ℂ K.H

#print axioms ShortSchedule.Approximates
#print axioms ShortSchedule.Minor
#print axioms ShortSchedule.LowerClaim
#print axioms ShortSchedule.InfiniteClaim
end ShortSchedule
