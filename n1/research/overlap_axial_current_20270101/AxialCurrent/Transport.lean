import AxialCurrent.Tensor

/-! An explicit ordering for each contraction of the four indices. The source transforms using only the current and charge spin laws. -/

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

theorem reorder_b {V : Type*} [AddCommMonoid V] (f : Four V) :
    (∑ d, ∑ b, ∑ c, ∑ a, f b a c d) = ∑ b, ∑ a, ∑ c, ∑ d, f b a c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← MassScalar.last_first]
  exact Finset.sum_comm

set_option maxHeartbeats 700000 in
theorem transport_source (cs : CurrentSpinT T) (sp : ChargeSpinT T)
    (A B : SL2) (j i k l : Fin 2) :
    T.rot (A,B) (source T j i k l) = act A B (source T) j i k l := by
  simp only [source,TraceSpin.j,jb,map_sub,sp.spinb,sp.spin,cs.J,cs.Jb,map_sum,map_smul,
    act,pairAct,Finset.smul_sum,smul_sub,Finset.sum_sub_distrib]
  apply congrArg₂ (· - ·)
  · rw [reorder_b (fun b a c d =>
        (B⁻¹).1 l d • (((A⁻¹).1 j b * (B⁻¹).1 k c * (A⁻¹).1 i a) •
          T.δb d (T.bi (fun μ => T.J μ a) b c)))]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [smul_smul,smul_smul]
    congr 1
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [smul_smul,smul_smul]
    congr 1
    ring

theorem mix_rot (sp : ChargeSpinT T) (A B : SL2) (i l : Fin 2) (V : T.L) :
    T.rot (A,B) (mixedQ T i l V) = ∑ a, ∑ d,
      ((A⁻¹).1 i a * (B⁻¹).1 l d) • mixedQ T a d (T.rot (A,B) V) := by
  simp only [mixedQ,LinearMap.add_apply,Module.End.mul_apply,map_add,sp.spin,sp.spinb,
    map_sum,map_smul,Finset.smul_sum,smul_add,Finset.sum_add_distrib]
  congr 1
  · simp only [smul_smul]
  · rw [Finset.sum_comm]
    simp only [smul_smul,mul_comm]

end AxialCurrent

#print axioms AxialCurrent.reorder_b
#print axioms AxialCurrent.transport_source
#print axioms AxialCurrent.mix_rot
