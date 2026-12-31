import AxialCurrent.Mirror

/-! Take the difference of the two variations before contracting the vector index. This removes the entire stress and dual improvement terms, with no stress symmetry or trace hypothesis. -/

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
open TraceSpin
namespace AxialCurrent

variable {T : Theory}

def MirrorLaw (T : Theory) : Prop :=
  ∀ i μ l, T.δ i (T.Jb μ l) = (T.a : ℂ) • ∑ ν, tm ν i l •
    (T.Θ μ ν - (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)

theorem difference (h : TwoT T) (m : MirrorLaw T) (μ i l) :
    T.δb l (T.J μ i) - T.δ i (T.Jb μ l) =
    (T.a : ℂ) • (T.dd i l (T.R μ) - tm μ i l • T.divR) := by
  have c : (∑ ν, tm ν i l • T.C1 μ ν) =
      T.dd i l (T.R μ) - tm μ i l • T.divR := by
    simp only [Theory.C1,smul_sub,Finset.sum_sub_distrib,Theory.dd,LinearMap.sum_apply,
      LinearMap.smul_apply]
    simp [smul_ite]
  rw [h.δbJ,m,← smul_sub,← c,← Finset.sum_sub_distrib]
  exact congrArg ((T.a : ℂ) • ·) (Finset.sum_congr rfl fun ν _ => by module)

theorem t_pair (j k i l : Fin 2) :
    ∑ μ, tm μ j k * tm μ i l = 2 * eps j i * eps k l := by
  fin_cases j <;> fin_cases k <;> fin_cases i <;> fin_cases l <;>
    simp [tm,pauli,eps,Fin.sum_univ_four,Matrix.one_apply,Complex.ext_iff] <;> norm_num

theorem source_eq (al : LabelAlgebraT T) (h : TwoT T) (m : MirrorLaw T) (j i k l) :
    source T j i k l = axial T j i k l - (2 * eps j i * eps k l) •
      ((T.a : ℂ) • T.divR) := by
  rw [source,TraceSpin.j,jb,Theory.bi,Theory.bi,map_sum,map_sum,← Finset.sum_sub_distrib]
  simp only [map_smul,← smul_sub,difference h m]
  rw [axial,mix_applied al,Theory.bi,map_sum,← t_pair,Finset.sum_smul,Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul]
  module

theorem b_answer (al : LabelAlgebraT T) (h : TwoT T) (m : MirrorLaw T) (j k i l) :
    T.δb l (answer T j k i) =
      -T.δ i (T.δb l (T.bi T.R j k) + jb T j k l) +
      (2 * eps j i * eps k l) • ((T.a : ℂ) • T.divR) := by
  have e := source_eq al h m j i k l
  rw [source,axial,mixedQ,LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply] at e
  rw [answer,map_sub,map_add]
  linear_combination (norm := module) -e

end AxialCurrent

#print axioms AxialCurrent.difference
#print axioms AxialCurrent.t_pair
#print axioms AxialCurrent.source_eq
#print axioms AxialCurrent.b_answer
