import XuGap.NativeMagneticSampling947
import XuGap.NativeMagneticSmoothPerturb947
namespace XuGap.NativeCayleyJointSmooth947
set_option maxHeartbeats 500000
noncomputable section
open scoped Matrix
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativeMagneticSampling947 XuGap.NativeMagneticCayley947
open XuGap.NativeMagneticNeutralLift947 XuGap.NativeMagneticSmoothPerturb947
open XuGap.MagneticMixedDerivatives947

/-- Matrix coordinates of the literal midpoint Cayley link, defining
the same finite P reference already shown to be SU2 and seam compatible.
All finite smoothness is in actual lifted chart coordinates. -/
theorem cayley_joint_coordinate (k:ℕ) (i j:Fin 2):
    ContDiff ℝ k (fun p : (ℝ × ℂ) => cayleyMat p.1 p.2 i j):=by
  have hnorm:ContDiff ℝ k (fun p : (ℝ × ℂ) => Complex.normSq p.2):=by
    simp only [Complex.normSq_apply]
    have hr:ContDiff ℝ k (fun p : (ℝ × ℂ) =>  p.2.re):=Complex.reCLM.contDiff.comp contDiff_snd
    have hi:ContDiff ℝ k (fun p : (ℝ × ℂ) =>  p.2.im):=Complex.imCLM.contDiff.comp contDiff_snd
    exact (hr.mul hr).add (hi.mul hi)
  have hden:ContDiff ℝ k (fun p : (ℝ × ℂ) => cayleyDen p.1 p.2):=
    contDiff_const.add ((contDiff_fst.pow 2).mul hnorm)
  have hdiag:ContDiff ℝ k (fun p : (ℝ × ℂ) => (cayleyDiag p.1 p.2:ℂ)):=by
    apply Complex.ofRealCLM.contDiff.comp
    exact (contDiff_const.sub ((contDiff_fst.pow 2).mul hnorm)).div hden (fun p : (ℝ × ℂ) => (cayleyDen_pos p.1 p.2).ne')
  have hoff:ContDiff ℝ k (fun p : (ℝ × ℂ) => cayleyOff p.1 p.2):=by
    unfold cayleyOff
    have hc:ContDiff ℝ k (fun p : (ℝ × ℂ) => (p.1:ℂ)):=Complex.ofRealCLM.contDiff.comp contDiff_fst
    have hInv:ContDiff ℝ k (fun p : (ℝ × ℂ) => (cayleyDen p.1 p.2)⁻¹):=by
      simpa [one_div] using (contDiff_const.div hden (fun p : (ℝ × ℂ) => (cayleyDen_pos p.1 p.2).ne') : ContDiff ℝ k (fun p : ℝ × ℂ => (1:ℝ)/cayleyDen p.1 p.2))
    have hd:ContDiff ℝ k (fun p : (ℝ × ℂ) => (((cayleyDen p.1 p.2)⁻¹:ℝ):ℂ)):=Complex.ofRealCLM.contDiff.comp hInv
    have hconst:ContDiff ℝ k (fun (_ : ℝ × ℂ) => (-2*Complex.I:ℂ)):=contDiff_const
    have hz:ContDiff ℝ k (fun (p : ℝ × ℂ) => p.2):=contDiff_snd
    simpa [div_eq_mul_inv,Complex.ofReal_inv] using ((hconst.mul hc).mul hz).mul hd
  fin_cases i <;> fin_cases j
  · exact hdiag
  · exact hoff
  · exact (Complex.conjCLE.contDiff.comp hoff).neg
  · simpa [cayleyMat] using hdiag

end
end XuGap.NativeCayleyJointSmooth947
#print axioms XuGap.NativeCayleyJointSmooth947.cayley_joint_coordinate
