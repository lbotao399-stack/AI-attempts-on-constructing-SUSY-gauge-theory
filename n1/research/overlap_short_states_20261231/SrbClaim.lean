import SrpClaim

/-!
# Eventual estimates on the actual schedule, with constants allowed to depend on the tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ShortSchedule

open MeanScaling
variable {x r : ℕ → ℝ} {δ : ℝ}
open LevelReadings LocalVacuumTests VacuumTestsFree SmoothProfiles
open SectorMoments (Width)
variable {n m : ℕ} {F : Retractions} {D : ℕ → Table n} {w : Window}
variable {S : Schwinger} {o : Ops} {R : Reference} {J : Label.dim n →ₗ[ℂ] Label}

def Loss (x u v : ℕ → ℝ) : Prop :=
  ∃ B C : ℝ, ∀ᶠ q in atTop, u q ≤ B * polynomial (x q) ^ C * v q

def Accurate (x : ℕ → ℝ) (f : ℕ → ℂ) (z : ℂ) : Prop :=
  Loss x (fun q => ‖f q - z‖) (fun q => error (x q))

def UpperError (x : ℕ → ℝ) (f : ℕ → ℂ) (z : ℂ) : Prop :=
  Loss x (fun q => (f q).re - z.re) (fun q => error (x q))

def Size (F : Retractions) (x r : ℕ → ℝ) (D : ℕ → Table n) : Prop :=
  ∀ γ : ↥(multi n), ∀ k ≤ n - 2 * order γ.val, ∀ (i : Width k) (j : Width n),
    ∀ ε : ℝ, 0 < ε → Loss x (fun q => ‖coeff F k i (D q γ j)‖)
      (fun q => r q ^ (degree γ.val k - ε))

def Second (S : Schwinger) (o : Ops) (x r : ℕ → ℝ) (D : ℕ → Table n)
    (R : Reference) (J : Label.dim n →ₗ[ℂ] Label) (O : Set E4) (w : Window) (d : ℕ) : Prop :=
  ∀ (i j : Width n) (f : Probe w), Admissible O d f →
    Accurate x (fun q => MeanScaling.two S o (D q) (r q) i j f)
      (twoRef R J (SectorMoments.labels n i) (SectorMoments.labels n j) f)

def Fourth (S : Schwinger) (o : Ops) (x r : ℕ → ℝ) (D : ℕ → Table n)
    (R : Reference) (J : Label.dim n →ₗ[ℂ] Label) (O : Set E4) (w : Window) (d : ℕ) : Prop :=
  ∀ (i j : Width n) (k : ℕ) (f g : Probe w), Admissible O d f → Admissible O d g →
    UpperError x (fun q => MeanScaling.four S o (D q) (r q) i j k f g)
      (fourRef R J (SectorMoments.labels n i) (SectorMoments.labels n j) k f g)

def Short (S : Schwinger) (o : Ops) : Prop :=
  ∀ n, ∃ (x r : ℕ → ℝ) (F : Retractions) (D : ℕ → Table n) (R : Reference)
    (J : Label.dim n →ₗ[ℂ] Label) (O : Set E4) (w : Window) (d : ℕ),
    Schedule x r ∧ Size F x r D ∧ IsOpen O ∧ O.Nonempty ∧ O ⊆ inside w ∧
    ModelsFree R J ∧ Second S o x r D R J O w d ∧ Fourth S o x r D R J O w d

def SizeClaim : Prop :=
  ∀ {x r : ℕ → ℝ}, Schedule x r → ∀ {n : ℕ} {F : Retractions} {D : ℕ → Table n},
    Size F x r D → MatrixLimits F r D

def ShortClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → Chosen P E →
    (∀ s : Selection P.R, Short s.S (E.o s)) →
    FreeLimitLevel P E ∧ FreeLimit P E ∧ SectorFreeLimit P

#print axioms ShortSchedule.Loss
#print axioms ShortSchedule.Accurate
#print axioms ShortSchedule.UpperError
#print axioms ShortSchedule.Size
#print axioms ShortSchedule.Second
#print axioms ShortSchedule.Fourth
#print axioms ShortSchedule.Short
#print axioms ShortSchedule.SizeClaim
#print axioms ShortSchedule.ShortClaim
end ShortSchedule
