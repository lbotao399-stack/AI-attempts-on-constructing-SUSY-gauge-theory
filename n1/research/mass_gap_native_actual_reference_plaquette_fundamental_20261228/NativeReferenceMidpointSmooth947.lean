import XuGap.NativeCayleyJointSmooth947
namespace XuGap.NativeReferenceMidpointSmooth947
noncomputable section
open scoped Matrix
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativeMagneticSampling947 XuGap.NativeMagneticCayley947
open XuGap.NativeMagneticNeutralLift947 XuGap.NativeMagneticSmoothPerturb947
open XuGap.MagneticMixedDerivatives947 XuGap.NativeCayleyJointSmooth947

theorem midpoint_contDiff (k:ℕ):
    ContDiff ℝ k (fun p : (ℝ × Vec) => p.2+(p.1/2)•e 0):=by
  have hh:ContDiff ℝ k (fun (p : ℝ × Vec) => p.1):=contDiff_fst
  have hs:ContDiff ℝ k (fun (p : ℝ × Vec) => p.1/2):=hh.div_const 2
  have he:ContDiff ℝ k (fun (_ : ℝ × Vec) => e 0):=contDiff_const
  have hx:ContDiff ℝ k (fun (p : ℝ × Vec) => p.2):=contDiff_snd
  exact hx.add (hs.smul he)

theorem midpoint_phi_contDiff (k:ℕ):ContDiff ℝ k (fun (p : ℝ × Vec) => perturbPhi (p.2+(p.1/2)•e 0)):=
  (perturbPhi_contDiff_nat k).comp (midpoint_contDiff k)

theorem midpoint_parameter_contDiff (eps:ℝ) (k:ℕ):
    ContDiff ℝ k (fun p : (ℝ × Vec) =>  -eps*p.1/2):=by
  have hh:ContDiff ℝ k (fun (p : ℝ × Vec) => p.1):=contDiff_fst
  have hc:ContDiff ℝ k (fun (_ : ℝ × Vec) =>  -eps):=contDiff_const
  exact (hc.mul hh).div_const 2

set_option maxHeartbeats 800000 in
theorem midpoint_matrix_contDiff (eps:ℝ) (k:ℕ) (i j:Fin 2):
    ContDiff ℝ k (fun p : (ℝ × Vec) => cayleyMat (-eps*p.1/2) (perturbPhi (p.2+(p.1/2)•e 0)) i j):=by
  let F : (ℝ × ℂ) → ℂ:=fun q=>cayleyMat q.1 q.2 i j
  let G : (ℝ × Vec) → (ℝ × ℂ):=fun p=>(-eps*p.1/2,perturbPhi (p.2+(p.1/2)•e 0))
  have hF:ContDiff ℝ k F:=cayley_joint_coordinate k i j
  have hG:ContDiff ℝ k G:=(midpoint_parameter_contDiff eps k).prodMk (midpoint_phi_contDiff k)
  have hh:ContDiff ℝ k (F ∘ G):=hF.comp hG
  simpa only [Function.comp_def,F,G] using hh

end
end XuGap.NativeReferenceMidpointSmooth947
#print axioms XuGap.NativeReferenceMidpointSmooth947.midpoint_contDiff
#print axioms XuGap.NativeReferenceMidpointSmooth947.midpoint_phi_contDiff
#print axioms XuGap.NativeReferenceMidpointSmooth947.midpoint_parameter_contDiff
#print axioms XuGap.NativeReferenceMidpointSmooth947.midpoint_matrix_contDiff
