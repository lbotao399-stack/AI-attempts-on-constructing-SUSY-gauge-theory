import RegularSquare

/-!
# Gain one power of momentum on every localized weak amplitude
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

theorem cover_read_step (hu : LocallyIntegrable u) (t : weakCover ε u)
    (p : EuclideanSpace ℝ (Fin 4)) (a : ContDiff ℝ ∞ f) (b : HasCompactSupport f) :
    ‖p‖ * ‖coverRead u f p‖ ≤
      ∑ i, ‖coverRead u (continuumDirac ε (fun x => diracSpin i (f x))) p‖ := by
  by_cases z : p = 0
  · rw [z,norm_zero,zero_mul]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr z)
  rw [←mul_assoc,←pow_two,Finset.mul_sum]
  have e : ‖p‖^2 = ‖(↑(‖p‖^2:ℝ):ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  rw [e,←norm_mul,cover_symbol_square hu p a b]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨k,v⟩ := smooth_spin_test i a b
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul (PiLp.norm_apply_le p i) (dirac_symbol_decay hu t p k v)
    (norm_nonneg _) (norm_nonneg _)

theorem cover_read_decay (hu : LocallyIntegrable u) (t : weakCover ε u)
    (n : ℕ) (a : ContDiff ℝ ∞ f) (b : HasCompactSupport f) :
    ∃ C : ℝ, ∀ p, (1+‖p‖)^n * ‖coverRead u f p‖ ≤ C := by
  induction n generalizing f with
  | zero =>
    exact ⟨_,fun p => by simpa only [pow_zero,one_mul] using cover_read_bound u f p⟩
  | succ n ih =>
    obtain ⟨C,k⟩ := ih a b
    have l (i : Fin 4) : ∃ B : ℝ, ∀ p, (1+‖p‖)^n *
        ‖coverRead u (continuumDirac ε (fun x => diracSpin i (f x))) p‖ ≤ B := by
      obtain ⟨d,h⟩ := smooth_spin_test i a b
      exact ih (regular_dirac ε d) (dirac_compact ε d h)
    choose B v using l
    refine ⟨C + ∑ i, B i,fun p => ?_⟩
    rw [pow_succ,mul_assoc,add_mul,one_mul,mul_add]
    refine add_le_add (k p) ((mul_le_mul_of_nonneg_left (cover_read_step hu t p a b)
      (by positivity : 0 ≤ (1+‖p‖)^n)).trans ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => v i p

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.cover_read_step
#print axioms XuGap.MagneticGrid.cover_read_decay
