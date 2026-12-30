import TwistedVacuum.Rotate
import TwistedVacuum.Planes

/-! Hermiticity and the vanishing of the trace hold even before pairing the two halves. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
variable {n : ℕ} [NeZero n]
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01
variable {a μ : Fin 4} {x y : Site n}

theorem segment_star (S : Axes) (U : Config n) (μ : Fin 4) (x y : Site n) :
    star (segment S U μ y x) = segment S U μ x y := by
  simp only [segment,star_add,apply_ite star,term_star,star_star,star_zero,
    Bool.not_false,Bool.not_true]
  rw [add_comm]

theorem block_star (S : Axes) (U : Config n) (x y : Site n) :
    star (siteBlock y x (mixed S U)) = siteBlock x y (mixed S U) := by
  rw [block_formula,block_formula,star_add,star_sum]
  simp only [segment_star,star_smul,apply_ite star,star_zero,fiberSpin_star,grading_star]
  simp [eq_comm]

theorem hermitian (S : Axes) (U : Config n) : star (mixed S U) = mixed S U := by
  ext i j
  exact congrFun (congrFun (block_star S U i.1 j.1) i.2) j.2

theorem axis_move (hn : EvenBox n) (μ : Fin 4) (x : Site n) : x ≠ advance x μ := by
  intro h
  have e := congrArg (fun y => (coord y μ).val) h
  dsimp only at e
  rw [forward_val] at e
  have t := hn.size
  split at e <;> omega

theorem diagonal_site (hn : EvenBox n) (S : Axes) (U : Config n) (x : Site n) :
    siteBlock x x (mixed S U) = (3:ℂ) • fiberSpin gradingSpin := by
  simp [block_formula,segment,axis_move hn]

theorem spin_trace : Matrix.trace (fiberSpin gradingSpin) = 0 := by
  norm_num [Matrix.trace,Fintype.sum_prod_type,Fin.sum_univ_four,Fin.sum_univ_three,
    fiberSpin,gradingSpin,Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply]
  simp only [show (2:Fin 4)=Fin.succ (Fin.succ 0) from rfl,
    show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,Matrix.cons_val_zero]
  norm_num

theorem trace_site (hn : EvenBox n) (S : Axes) (U : Config n) (x : Site n) :
    Matrix.trace (siteBlock x x (mixed S U)) = 0 := by
  rw [diagonal_site hn, Matrix.trace_smul,spin_trace,smul_zero]

#print axioms TwistedVacuum.segment_star
#print axioms TwistedVacuum.block_star
#print axioms TwistedVacuum.hermitian
#print axioms TwistedVacuum.axis_move
#print axioms TwistedVacuum.diagonal_site
#print axioms TwistedVacuum.spin_trace
#print axioms TwistedVacuum.trace_site

end TwistedVacuum
end
