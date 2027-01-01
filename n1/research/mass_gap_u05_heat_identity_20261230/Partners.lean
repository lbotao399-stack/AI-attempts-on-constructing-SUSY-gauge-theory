import ThermalWords.Bilinears

/-! Time evolution on the partner creation rows has the opposite sign because of the Wilson bilinear symmetry. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)
open XuGap.ActualU2SpinReality
variable {H : Op n}
variable [NeZero n]

def partnerCreation (F : Fermions (Slot n) A) := rows J F.creation

theorem partner_reverse (e : Hᵀ * J = J * H) : H * J = J * Hᵀ := by
  have z := congrArg (fun M : Op n => J * M * J) e
  dsimp only at z
  rw [← Matrix.mul_assoc J J,J_square,Matrix.neg_mul,Matrix.one_mul,Matrix.neg_mul,
    Matrix.mul_assoc J _ J,Matrix.mul_assoc Hᵀ,J_square,Matrix.mul_neg,Matrix.mul_one,Matrix.mul_neg] at z
  exact (neg_inj.mp z).symm

theorem partner_quantize (h : Filled F occupation) (e : Hᵀ * J = J * H) (i : Slot n) :
    bracket (partnerCreation F i) (quantize F H) = rows (-H) (partnerCreation F) i := by
  have aux (j : Slot n) := create_quantize F h H j
  have add : bracket (partnerCreation F i) (quantize F H) =
      -rows J (rows Hᵀ F.creation) i := by
    change (∑ j, J i j • F.creation j) * quantize F H -
      quantize F H * (∑ j, J i j • F.creation j) = _
    unfold rows
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm,smul_mul_assoc,← smul_sub,← smul_neg]
    exact congrArg (fun v => J i j • v) (aux j)
  rw [add,← rows_mul,partnerCreation,← rows_mul,Matrix.neg_mul,partner_reverse e]
  simp [rows]

variable [CompleteSpace A]

omit [NeZero n] in
theorem move_remove (h : Filled F occupation) (H : Op n) (i : Slot n) (u : ℝ) :
    F.removal i * flow (quantize F H) u = flow (quantize F H) u * rows (flow H u) F.removal i :=
  row_transport H _ (remove_quantize F h H) i u

theorem move_partner (h : Filled F occupation) (e : Hᵀ * J = J * H) (i : Slot n) (u : ℝ) :
    partnerCreation F i * flow (quantize F H) u =
      flow (quantize F H) u * rows (flow (-H) u) (partnerCreation F) i :=
  row_transport _ _ (partner_quantize F h e) i u

#print axioms ThermalWords.partnerCreation
#print axioms ThermalWords.partner_reverse
#print axioms ThermalWords.partner_quantize
#print axioms ThermalWords.move_remove
#print axioms ThermalWords.move_partner

end ThermalWords
end
