import AxialCurrent.Tensor
import AxialCurrent.Difference

/-! The trace of the mixed derivative is twice the divergence in this convention. Reconstruct the derivative tensor directly from the measured source. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
namespace AxialCurrent

variable {T : Theory}

theorem inverse_pair (μ ν : Fin 4) :
    (tm μ 0 0 * tm ν 1 1 - tm μ 1 0 * tm ν 0 1) -
    (tm μ 0 1 * tm ν 1 0 - tm μ 1 1 * tm ν 0 0) = if μ = ν then 2 else 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [tm,pauli,Matrix.one_apply,Complex.ext_iff] <;> norm_num

theorem double_sum (al : LabelAlgebraT T) (j i k l) :
    axial T j i k l = ∑ μ, ∑ ν, (tm μ j k * tm ν i l) •
      ((T.a : ℂ) • T.der ν (T.R μ)) := by
  rw [axial,mix_applied al,Theory.bi,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul,Theory.dd,LinearMap.sum_apply,Finset.smul_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun ν _ => by rw [LinearMap.smul_apply]; module

theorem scalar_axial (al : LabelAlgebraT T) :
    scalar (axial T) = (2:ℂ) • (T.a:ℂ) • T.divR := by
  simp only [scalar,double_sum al,← Finset.sum_sub_distrib,← sub_smul,inverse_pair,
    Theory.divR,Finset.smul_sum]
  exact Finset.sum_congr rfl fun μ _ => by simp [ite_smul]

theorem scalar_source (al : LabelAlgebraT T) (h : TwoT T) (m : MirrorLaw T) :
    scalar (source T) = (-6:ℂ) • (T.a:ℂ) • T.divR := by
  have q := scalar_axial al
  unfold scalar at q ⊢
  simp only [source_eq al h m]
  simp only [show eps 0 1 = 1 by simp [eps],show eps 1 0 = -1 by simp [eps]]
  linear_combination (norm := module) q

theorem recover (al : LabelAlgebraT T) (h : TwoT T) (m : MirrorLaw T) :
    axial T = source T + insert ((-1/3 : ℂ) • scalar (source T)) := by
  funext j i k l
  rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,insert,
    scalar_source al h m,source_eq al h m]
  module

end AxialCurrent

#print axioms AxialCurrent.inverse_pair
#print axioms AxialCurrent.double_sum
#print axioms AxialCurrent.scalar_axial
#print axioms AxialCurrent.scalar_source
#print axioms AxialCurrent.recover
