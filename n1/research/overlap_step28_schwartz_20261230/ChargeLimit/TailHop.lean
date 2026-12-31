import ChargeLimit.EquationHopping

/-! The actual hopping derivative is a jump with one nonzero color
block. Its norm is bounded uniformly, with the signed AP seam left in place. -/
noncomputable section
open Paper Matrix Filter YM.CF
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tail
attribute [local instance] YM.CF.opCStarAlgebra

open Equation (Edge)
variable {N : ℕ+} {V : GaugeField N} {cut : Lattice N} {e : Edge N} {r : Bool} {a : Fin 3}

open YM.CF.Lat
open scoped Kronecker

def speed (a : Fin 3) : ℝ := ‖ad (Complex.I • pauli a)‖

lemma speed_nonneg (a : Fin 3) : 0 ≤ speed a := norm_nonneg _

lemma adj_norm (r : Bool) (a : Fin 3) (g : SU2) :
    ‖Equation.adjVelocity r a g‖ = speed a := by
  have u := adjoint_unitary g
  cases r
  · exact CStarRing.norm_mul_mem_unitary _ u
  change ‖-(adjoint g * ad (Complex.I • pauli a))‖ = _
  rw [norm_neg,CStarRing.norm_mem_unitary_mul _ u]
  rfl

def block (r : Bool) (cut : Lattice N) (V : GaugeField N) (e : Edge N)
    (a : Fin 3) (i : Fin 4) (x : Lattice N) : Op (SpinIdx × Fin 3) :=
  seam cut x i • ((1 : Op SpinIdx) ⊗ₖ
    (if (x,i) = e then Equation.adjVelocity r a (V e) else 0))

theorem hop_bound (r : Bool) (cut : Lattice N) (V : GaugeField N) (e : Edge N)
    (a : Fin 3) (i : Fin 4) : ‖Equation.hop r cut V e a i‖ ≤ speed a := by
  have h : Equation.hop r cut V e a i = jump (advance i) (block r cut V e a i) := rfl
  rw [h]
  refine jump_bound _ _ (speed_nonneg a) fun x => ?_
  rw [block,norm_smul,seam_norm,one_mul]
  refine (replicas_bound (X:=SpinIdx) _).trans ?_
  split_ifs
  · exact (adj_norm _ _ _).le
  rw [norm_zero]
  exact speed_nonneg a

end ChargeLimit.Tail
