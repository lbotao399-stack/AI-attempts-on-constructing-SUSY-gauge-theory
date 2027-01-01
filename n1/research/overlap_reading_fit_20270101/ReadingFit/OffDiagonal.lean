import ReadingFit.Measured
import ReadingFit.FirstOrder

/-! A literal mixed component from the fourth donor matrix. The sign includes the complement for the plus slot and the momentum convention. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
namespace ReadingFit

def source (c : Fin 3) : Atom := (0,0,c)
def query (c : Fin 3) : Atom := (first 3,2,c)
def cost (K : Kernel) (M : ℕ) : ℝ := 1/(2*(M:ℝ)*K.transfer M)

theorem donor_mixed : vertex 3 0 2 = Complex.I := by
  simp only [vertex,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_four]
  change Complex.I * (1*1+0*0+0*0+0*0) = Complex.I
  ring

variable (K : Kernel) (M : ℕ) [NeZero M]

theorem mixed :
    monomial (first 3) (first 3) * block (table K M) (first 3) 0 2 = -(cost K M:ℂ) := by
  rw [linear_monomial,block,if_pos (by decide),if_neg (fun e => first_ne 3 e.1),
    physical_first,donor_mixed,zero_sub,neg_mul_neg,← mul_div_assoc,Complex.I_mul_I]
  simp only [cost,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_ofNat,neg_div]

theorem cost_pos : 0 < cost K M := by
  have a := K.transfer_pos M
  have m : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  unfold cost
  positivity

theorem measured_cost : cost .measured M = (1 + (M:ℝ)⁻¹) / 4 := by
  have m : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  unfold cost Kernel.transfer
  field_simp [show (M:ℝ)+1 ≠ 0 by positivity]
  ring

theorem smooth_cost : cost .smooth M = 1/2 := by
  have m : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  unfold cost Kernel.transfer
  field_simp

theorem cost_floor : 1/4 < cost K M := by
  cases K with
  | smooth => rw [smooth_cost]; norm_num
  | measured =>
    rw [measured_cost]
    have m : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
    linarith [inv_pos.mpr m]

end ReadingFit

#print axioms ReadingFit.donor_mixed
#print axioms ReadingFit.mixed
#print axioms ReadingFit.cost_pos
#print axioms ReadingFit.measured_cost
#print axioms ReadingFit.smooth_cost
#print axioms ReadingFit.cost_floor
