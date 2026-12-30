import RegularSpin

/-!
# The square of the principal symbol in the original four directions
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}
variable {p : EuclideanSpace ℝ (Fin 4)}

def diracSymbol (p : EuclideanSpace ℝ (Fin 4)) (v : Fiber) : Fiber :=
  ∑ i, (p i:ℂ) • diracSpin i v

theorem dirac_spin_symbol (p : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) (v : Fiber) :
    diracSpin i (diracSymbol p v) + diracSymbol p (diracSpin i v) =
      (p i:ℂ) • (v+v) := by
  rw [diracSymbol,diracSymbol,map_sum,←Finset.sum_add_distrib]
  rw [Finset.sum_eq_single i]
  · rw [map_smul,dirac_spin_sq,smul_add]
  · intro j _ q
    rw [map_smul,dirac_spin_anti q.symm,smul_neg,neg_add_cancel]
  simp

theorem dirac_symbol_square (p : EuclideanSpace ℝ (Fin 4)) (v : Fiber) :
    ∑ i, (p i:ℂ) • diracSymbol p (diracSpin i v) = ((‖p‖^2:ℝ):ℂ) • v := by
  let z := ∑ i, (p i:ℂ) • diracSymbol p (diracSpin i v)
  have m : (∑ i, (p i:ℂ) • diracSpin i (diracSymbol p v)) = z := by
    simp only [z,diracSymbol,map_sum,map_smul,Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have t : z + z = ((‖p‖^2:ℝ):ℂ) • v + ((‖p‖^2:ℝ):ℂ) • v := by
    conv_lhs => lhs; rw [←m]
    unfold z
    rw [←Finset.sum_add_distrib,←smul_add,PiLp.norm_sq_eq_of_L2,Complex.ofReal_sum,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [←smul_add,dirac_spin_symbol,smul_smul,Real.norm_eq_abs,sq_abs,Complex.ofReal_pow,pow_two]
  rw [←two_smul ℂ,←two_smul ℂ] at t
  exact (smul_right_injective Fiber (by norm_num : (2:ℂ) ≠ 0)) t

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.dirac_spin_symbol
#print axioms XuGap.MagneticGrid.dirac_symbol_square
