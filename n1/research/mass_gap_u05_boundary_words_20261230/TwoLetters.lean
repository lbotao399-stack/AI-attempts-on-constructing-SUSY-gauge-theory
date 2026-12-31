import BoundaryWords.Resolution
import BoundaryWords.SiteMirror
import XuGap.RowCombination

/-! The equation of motion for an unsummed on-site pair, using the original orientation and the full ordered coefficient. -/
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

def rawPair (i : Slot n) := FreeAlgebra.ι ℂ i * LatticeGap.row (charge i)

theorem pair_rows (U : Config n) (m : ℝ) (i : Slot n) :
    berezin U m (rawPair i) = orderedWord (slotCount n) 2
      (orderedMatrix (majoranaMatrix U m))
      (appendRows (fun j : Fin 0 => Fin.elim0 j) (basisRow (slotOrder n i))
        (orderedMatrix charge (slotOrder n i))) := by
  let f : Fin 2 → Slot n → ℂ := ![(1:Op n) i,charge i]
  have e : (List.ofFn (fun j => LatticeGap.row (f j))).prod = rawPair i := by
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_cons,
      List.prod_nil,mul_one]
    change LatticeGap.row ((1 : Op n) i) * LatticeGap.row (charge i) = _
    simp only [rawPair,LatticeGap.row,Matrix.one_apply,ite_smul,one_smul,zero_smul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [← e,berezin_rows,fieldWord]
  congr 1
  funext j k
  fin_cases j
  · change (1 : Op n) i ((slotOrder n).symm k) = basisRow (slotOrder n i) k
    simp only [Matrix.one_apply,basisRow,Equiv.eq_symm_apply]
  · change charge i _ = orderedMatrix charge (slotOrder n i) k
    simp [orderedMatrix]

theorem majorana_skew (h : gaugeDensity β U ≠ 0) (m : ℝ) :
    Skew (orderedMatrix (majoranaMatrix U m)) := by
  intro i j
  exact congrArg (fun M : Op n => M ((slotOrder n).symm i) ((slotOrder n).symm j))
    (actual_majorana_skew β U h m)

#print axioms BoundaryWords.rawPair
#print axioms BoundaryWords.pair_rows
#print axioms BoundaryWords.majorana_skew

end BoundaryWords
end
