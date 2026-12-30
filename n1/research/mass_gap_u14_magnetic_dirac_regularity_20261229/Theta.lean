import XuGap.NativeMagneticNeutralLift947

/-!
# Arbitrary derivative order on the actual two charged factors
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory


open XuGap.MagneticTheta947 XuGap.MagneticThetaJointDiff947
open XuGap.MagneticGroundCover947 XuGap.MagneticGroundFrame947
open XuGap.NativeGridCells947 XuGap.NativeMagneticNeutralLift947

theorem weighted_order (m : ℕ) (hm : 0 < m) (A : ℤ → ℂ) (C : ℝ)
    (hA : ∀ k, ‖A k‖ ≤ C) (n : ℕ) :
    ∀ p, ContDiff ℝ n (weightedTheta m A p) := by
  induction n with
  | zero =>
    intro p
    simpa only [Nat.cast_zero] using
      ((weightedTheta_contDiff_one m hm A C hA p).of_le
        (show (0:WithTop ℕ∞) ≤ 1 by norm_num))
  | succ n ih =>
    intro p
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨(weightedTheta_contDiff_one m hm A C hA p).differentiable le_rfl,by simp,?_⟩
    intro v
    simp_rw [weightedTheta_fderiv_apply m hm A C hA p]
    have x : ContDiff ℝ n (fun z : ℝ × ℝ => (z.1:ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    exact ((contDiff_const.mul (ih (p+1))).sub
      ((contDiff_const.mul x).mul (ih p))).const_smul _ |>.add
      ((contDiff_const.mul (ih (p+1))).const_smul _)

theorem weighted_smooth (m : ℕ) (hm : 0 < m) (A : ℤ → ℂ) (C : ℝ)
    (hA : ∀ k, ‖A k‖ ≤ C) : ContDiff ℝ ∞ (fun z : ℝ × ℝ => theta m A z.1 z.2) := by
  have he : weightedTheta m A 0 = (fun z : ℝ × ℝ => theta m A z.1 z.2) := by
    funext z
    simp [weightedTheta,weightedTerm,theta]
  rw [←he,contDiff_infty]
  exact fun n => weighted_order m hm A C hA n 0

theorem normalized_smooth (m : ℕ) (hm : 0 < m) (r : Fin m) :
    ContDiff ℝ ∞ (normalizedTheta m r) :=
  contDiff_const.mul (weighted_smooth m hm (amplitude m r) 1 (amplitude_bound m r))

theorem phi_smooth : ContDiff ℝ ∞ perturbPhi := by
  have h (i j : Fin 4) : ContDiff ℝ ∞ (fun x : Position => (x i,x j)) :=
    (contDiff_apply ℝ ℝ i).prodMk (contDiff_apply ℝ ℝ j)
  exact ((normalized_smooth 1 (by decide) 0).comp (h 0 1)).mul
    ((normalized_smooth 2 (by decide) 0).comp (h 2 3))

#print axioms XuGap.MagneticGrid.Regularity.weighted_order
#print axioms XuGap.MagneticGrid.Regularity.weighted_smooth
#print axioms XuGap.MagneticGrid.Regularity.normalized_smooth
#print axioms XuGap.MagneticGrid.Regularity.phi_smooth

end XuGap.MagneticGrid.Regularity
