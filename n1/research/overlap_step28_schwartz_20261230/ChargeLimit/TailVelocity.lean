import ChargeLimit.TailCliff
import ChargeLimit.TailHop

/-! Only the varied axis contributes. No volume factor or seam
exception enters the norm of the differentiated Hermitian Wilson operator. -/
noncomputable section
open Paper Matrix Filter YM.CF
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tail
attribute [local instance] YM.CF.opCStarAlgebra

open Equation (Edge)
variable {N : ℕ+} {V : GaugeField N} {cut : Lattice N} {e : Edge N} {r : Bool} {a : Fin 3}

lemma flat_hop (r : Bool) (cut : Lattice N) (V : GaugeField N) (e : Edge N)
    (a : Fin 3) {i : Fin 4} (h : i ≠ e.2) :
    Equation.hop r cut V e a i = 0 := by
  ext p q
  have k : (p.1,i) ≠ e := fun eq => h (congrArg Prod.snd eq)
  simp [Equation.hop,k]

lemma split_norm (N : ℕ+) (i : Fin 4) (A : FieldOp N) :
    ‖-((1/2:ℝ) • (A + star A)) + onSpin (gamma i) * ((1/2:ℝ) • (A - star A))‖ ≤
      2 * ‖A‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg,CStarRing.norm_mem_unitary_mul _ (gamma_unit N i),norm_smul,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have p := norm_add_le A (star A)
  have q := norm_sub_le A (star A)
  rw [norm_star] at p q
  linarith only [p,q]

theorem velocity (r : Bool) (cut : Lattice N) (V : GaugeField N) (e : Edge N)
    (a : Fin 3) : ‖Equation.velocity r cut V e a‖ ≤ 2 * speed a := by
  rw [Equation.velocity,CStarRing.norm_mem_unitary_mul _ (chir_unit N),Finset.sum_eq_single e.2]
  · exact (split_norm N e.2 _).trans
      (mul_le_mul_of_nonneg_left (hop_bound _ _ _ _ _ _) (by norm_num))
  · intro i _ h
    simp [flat_hop r cut V e a h]
  simp

end ChargeLimit.Tail
