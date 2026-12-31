import BoundaryWords.SiteMean
import LatticeDag.Witness.Corr

/-! The sum of all ordered bilinears reads the trace minus one per slot. This same observable has an exact local interpretation. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1AdmittedPolarityU01
variable {A : Op n} {t r : ℝ}
open scoped ComplexOrder
open MeasureTheory LatticeGap TwistedVacuum PairedWords
open XuGap.ActualU1SourceWellDefinedU01
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped BigOperators
variable {i j : Slot n}
open LatticeDag.Symmetry LatticeGap.Xi
variable {x : Site n} {a : ℝ} {α : Fin 4} {y : Fin 3}
open LatticeDag.ChargeWitness

def allPairs (n : ℕ) [NeZero n] : Obs n := ∑ x : Site n, order (sitePair x)

theorem read_all (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    berezin U m (allPairs n) = ((massive U m)⁻¹ - 1).trace * vacuum U m := by
  simp only [allPairs,sitePair,map_sum,ordered_pair h p b]
  rw [Matrix.trace]
  simp only [Slot,Fintype.sum_prod_type,Finset.sum_mul,Matrix.diag_apply,Matrix.sub_apply,
    Matrix.one_apply,if_pos rfl,ite_true]

theorem expect_all (he : Even n) (h : 0 < a) (β m : ℝ) :
    expect β m (fun _ => allPairs n) =
      (((n:ℝ)^4 * (4*a^3 * (pointValue a β m (0:Site n) plusRaw).re) : ℝ):ℂ) := by
  have e : (fun _ : Config n => allPairs n) =
      ∑ x : Site n, (fun _ : Config n => order (sitePair x)) := by
    funext U
    rw [Finset.sum_apply,allPairs]
  rw [e,expect_sum _ _ _ _ (fun x => good_const (order (sitePair x)))]
  change (∑ x : Site n, siteMean β m x) = _
  simp_rw [fun x => site_mean_eq he β m x 0,local_mean he h]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Site,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]
  ring

#print axioms BoundaryWords.allPairs
#print axioms BoundaryWords.read_all
#print axioms BoundaryWords.expect_all

end BoundaryWords
end
