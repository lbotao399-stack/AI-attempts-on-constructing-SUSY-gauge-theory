import VfvVacuum

/-!
# The one-point vector vanishes for centered labels
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace VacuumTestsFree

open SmoothProfiles LevelReadings
open Function
open LatticeDag.Split
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window}

variable {x y : E4}
open Recon PointProfiles
variable {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth}

theorem one_zero : OneClaim := by
  intro M S G o κ A pt b uniq hk a V z h x hx
  have l := HeatLimit.single b.fields b.relativity.spectrum uniq hk.1 (atOne (M := M) A V x)
  rw [expectation b hk.1 a V hx,z _,zero_smul] at l
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) l
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [shift_one b hk.1 a V hx ht]
  exact flat pt b hk a h hx (by simpa [e0] using add_pos hx ht)

#print axioms VacuumTestsFree.one_zero
end VacuumTestsFree
