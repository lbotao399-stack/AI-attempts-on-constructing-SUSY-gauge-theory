import LvlClaim

/-!
# Add upper bounds without assuming convergence of the four-slot readings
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

theorem add_upper {x y : ℕ → ℝ} {b c : ℝ} (l : Upper x b) (r : Upper y c) :
    Upper (fun q => x q + y q) (b+c) := by
  intro t ht
  obtain ⟨u,h₁,h₂⟩ := exists_between (show b < t - c by linarith)
  filter_upwards [l u h₁,r (t-u) (by linarith)] with i hi hj
  exact (add_lt_add hi hj).trans_eq (by ring)

theorem sum_upper {I : Type} (s : Finset I) (x : I → ℕ → ℝ) (b : I → ℝ)
    (h : ∀ i, Upper (x i) (b i)) :
    Upper (fun q => ∑ i ∈ s, x i q) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact fun t ht => Eventually.of_forall fun _ => ht
  | @insert i t e ih =>
    simp only [Finset.sum_insert e]
    exact add_upper (h i) ih

#print axioms LocalVacuumTests.add_upper
#print axioms LocalVacuumTests.sum_upper
end LocalVacuumTests
