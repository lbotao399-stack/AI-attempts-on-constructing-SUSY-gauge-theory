import RegularEquation

/-!
# Contracting the weak Fourier equation with the original Clifford directions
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

theorem cover_symbol_square (hu : LocallyIntegrable u) (p : EuclideanSpace ℝ (Fin 4))
    (a : ContDiff ℝ ∞ f) (b : HasCompactSupport f) :
    (↑(‖p‖^2:ℝ):ℂ) * coverRead u f p =
      ∑ i, (p i:ℂ) * coverRead u (fun x => diracSymbol p (diracSpin i (f x))) p := by
  let r (i : Fin 4) (x : Vec) := diracSymbol p (diracSpin i (f x))
  have m (i : Fin 4) : Integrable (fun x => (p i:ℂ) * (diracWave p x * ⟪u x,r i x⟫_ℂ)) := by
    obtain ⟨c,k⟩ := smooth_spin_test i a b
    obtain ⟨z,j⟩ := symbol_test p c k
    exact (wave_integrable hu p z.continuous j).const_mul _
  simp only [coverRead,←integral_const_mul]
  rw [←integral_finset_sum Finset.univ (fun i _ => m i)]
  apply integral_congr_ae
  filter_upwards with x
  have w := congrArg (fun v => ⟪u x,v⟫_ℂ) (dirac_symbol_square p (f x))
  simp only [inner_sum,inner_smul_right] at w
  rw [mul_left_comm,←w,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem dirac_symbol_decay (hu : LocallyIntegrable u) (t : weakCover ε u)
    (p : EuclideanSpace ℝ (Fin 4)) (a : ContDiff ℝ ∞ f) (b : HasCompactSupport f) :
    ‖coverRead u (fun x => diracSymbol p (f x)) p‖ ≤ ‖coverRead u (continuumDirac ε f) p‖ := by
  have q := congrArg norm (eq_neg_of_add_eq_zero_left (cover_symbol hu t p a b))
  rw [q,norm_neg,norm_mul]
  have v : 1 ≤ ‖-2 * Real.pi * Complex.I‖ := by
    simp only [norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_ofNat]
    linarith [Real.pi_gt_three]
  exact le_mul_of_one_le_left (norm_nonneg _) v

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.cover_symbol_square
#print axioms XuGap.MagneticGrid.dirac_symbol_decay
