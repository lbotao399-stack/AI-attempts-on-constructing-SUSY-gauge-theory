import XuGap.NativeMagneticNeutralLift947
namespace XuGap.NativeMagneticSmoothPerturb947
noncomputable section
open XuGap.MagneticTheta947 XuGap.MagneticThetaJointDiff947 XuGap.MagneticGroundCover947
open XuGap.MagneticGroundFrame947 XuGap.MagneticGroundProjection947
open XuGap.NativeMagneticNeutralLift947 XuGap.NativeGridCells947

/-- Actual weighted theta cover is C^k for every fixed k. The induction
uses exactly the next weighted Fourier series already present in the
joint derivative identity, not an assumed elliptic regularity theorem. -/
theorem weightedTheta_contDiff_nat (m:ℕ) (hm:0 < m) (A:ℤ→ℂ) (C:ℝ)
    (hA:∀ k,‖A k‖≤C) (k:ℕ) (p:ℕ):
    ContDiff ℝ k (weightedTheta m A p):=by
  induction k generalizing p with
  | zero =>
    exact (weightedTheta_contDiff_one m hm A C hA p).of_le (by norm_num)
  | succ k ih =>
    have h0:=ih p
    have h1:=ih (p+1)
    have hd : Differentiable ℝ (weightedTheta m A p):=
      fun z=>(weightedTheta_fderiv_tsum m hm A C hA p z).differentiableAt
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨hd,by simp,?_⟩
    intro v
    simp_rw [weightedTheta_fderiv_apply m hm A C hA p]
    have hcast:ContDiff ℝ k (fun z:ℝ×ℝ=>(z.1:ℂ)):=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    exact ((contDiff_const.mul h1).sub ((contDiff_const.mul hcast).mul h0)).const_smul _ |>.add
      ((contDiff_const.mul h1).const_smul _)

theorem theta_contDiff_nat (m:ℕ) (hm:0 < m) (A:ℤ→ℂ) (C:ℝ)
    (hA:∀ k,‖A k‖≤C) (k:ℕ):
    ContDiff ℝ k (fun z:ℝ×ℝ=>theta m A z.1 z.2):=by
  have he:weightedTheta m A 0=(fun z:ℝ×ℝ=>theta m A z.1 z.2):=by
    funext z
    simp [weightedTheta,weightedTerm,theta]
  rw [←he]
  exact weightedTheta_contDiff_nat m hm A C hA k 0

theorem normalizedTheta_contDiff_nat (m:ℕ) (hm:0 < m) (r:Fin m) (k:ℕ):
    ContDiff ℝ k (normalizedTheta m r):=
  contDiff_const.mul (theta_contDiff_nat m hm (amplitude m r) 1 (amplitude_bound m r) k)

/-- The *same* normalized global magnetic perturbation used in
the strict opposing-chirality floor is smooth to every required finite
order, including third path derivatives and one h derivative. -/
theorem perturbPhi_contDiff_nat (k:ℕ):ContDiff ℝ k perturbPhi:=by
  have hpair (i j:Fin 4):ContDiff ℝ k (fun x:Position=>(x i,x j)):=
    (contDiff_apply ℝ ℝ i).prodMk (contDiff_apply ℝ ℝ j)
  exact ((normalizedTheta_contDiff_nat 1 (by norm_num) 0 k).comp (hpair 0 1)).mul
    ((normalizedTheta_contDiff_nat 2 (by norm_num) 0 k).comp (hpair 2 3))

end
end XuGap.NativeMagneticSmoothPerturb947
#print axioms XuGap.NativeMagneticSmoothPerturb947.weightedTheta_contDiff_nat
#print axioms XuGap.NativeMagneticSmoothPerturb947.theta_contDiff_nat
#print axioms XuGap.NativeMagneticSmoothPerturb947.normalizedTheta_contDiff_nat
#print axioms XuGap.NativeMagneticSmoothPerturb947.perturbPhi_contDiff_nat
