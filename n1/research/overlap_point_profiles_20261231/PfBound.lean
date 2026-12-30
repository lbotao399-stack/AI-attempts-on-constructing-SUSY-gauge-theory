import PfRead
import ThtEnd
import HdcProj

/-!
# The Euclidean square supplies a unit-mass real-time test at every larger tolerance
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace PointProfiles

open Recon
variable {M : Mixture} {S : Schwinger} {G : Points} {o : Ops}
variable {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth}
variable {m p : ℕ} {r d : ℝ}

theorem best_test {T : Theory} (b : Fields T) (sp : T.U.SpectrumIn forwardCone)
    (hk : IsHeat κ) (g : Fin m → Test) (W V : T.L) {ε : ℝ}
    (e : ‖(proj T (SectorMoments.productVector (whole T) g W V) : T.H)‖ ^ 2 -
      ‖SectorMoments.gram (whole T) g W V‖ ^ 2 < ε) :
    ∃ f, SectorMoments.UnitMass f ∧ SectorMoments.varianceBound T g W V f < ε := by
  have a := (HeatLimit.mixed sp hk (SectorMoments.productVector (whole T) g W V)).norm.pow 2
  have l := a.sub_const (‖SectorMoments.gram (whole T) g W V‖ ^ 2)
  obtain ⟨t,ht,j⟩ := ((eventually_gt_atTop 0).and (l.eventually (gt_mem_nhds e))).exists
  have h := SectorMoments.heat_mass hk ht
  exact ⟨κ t,h,(SectorMoments.four_two b g W V _ h).trans_lt j⟩

theorem transfer_bound (b : Built S G o M) (hk : IsHeat κ) (a : PointField M.T κ A)
    (hr : 0 < r) (hd : 0 < d) (P : Probes m p) (W V : Label) {ε : ℝ}
    (e : (squareTable G o P r d W V).re - ‖two G o P r W V‖ ^ 2 < ε) :
    ∃ f, SectorMoments.UnitMass f ∧
      SectorMoments.varianceBound M.T (liftTest κ P r) (M.read W) (M.read V) f < ε := by
  apply best_test b.fields b.relativity.spectrum hk
  rw [projection b.fields b.relativity.spectrum hk a hr hd,gram_two b hk a hr]
  rw [square_norm b hk a hr hd] at e
  exact lt_of_le_of_lt (sub_le_sub (pow_le_pow_left₀ (norm_nonneg _) (proj_norm _) 2) le_rfl) e

#print axioms PointProfiles.best_test
#print axioms PointProfiles.transfer_bound
end PointProfiles
