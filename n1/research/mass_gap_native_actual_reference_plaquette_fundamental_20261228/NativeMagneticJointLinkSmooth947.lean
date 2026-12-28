import XuGap.NativeReferenceMidpointSmooth947
namespace XuGap.NativeMagneticJointLinkSmooth947
noncomputable section
open scoped Matrix
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativeMagneticSampling947 XuGap.NativeMagneticCayley947
open XuGap.NativeMagneticNeutralLift947 XuGap.NativeMagneticSmoothPerturb947
open XuGap.MagneticMixedDerivatives947 XuGap.NativeReferenceMidpointSmooth947

theorem forward_phase_value (eps h:ℝ) (x:Vec) :
    ((forwardReferenceLink eps h 0 x:U):NativePTransitions947.Mat)=
    cayleyMat (-eps*h/2) (perturbPhi (x+(h/2)•e 0)):=rfl

theorem forward_phase_smooth (eps:ℝ) (k:ℕ) (i j:Fin 2):
    ContDiff ℝ k (fun p : (ℝ × Vec) => ((forwardReferenceLink eps p.1 0 p.2:U):NativePTransitions947.Mat) i j):=by
  simp_rw [forward_phase_value]
  exact midpoint_matrix_contDiff eps k i j

theorem diagonal_phase_smooth (k:ℕ) (f:ℝ×Vec→ℝ) (hf:ContDiff ℝ k f) (i j:Fin 2):
    ContDiff ℝ k (fun p : (ℝ × Vec) => diagonalRotation (f p) i j):=by
  have hExp:ContDiff ℝ k Complex.exp:=Complex.contDiff_exp (𝕜:=ℝ)
  have hc:ContDiff ℝ k (fun (p : ℝ × Vec) => (f p:ℂ)):=Complex.ofRealCLM.contDiff.comp hf
  have hI:ContDiff ℝ k (fun (_ : ℝ × Vec) => Complex.I):=contDiff_const
  have hnI:ContDiff ℝ k (fun (_ : ℝ × Vec) => -Complex.I):=contDiff_const
  fin_cases i <;> fin_cases j
  · change ContDiff ℝ k (fun (p : ℝ × Vec) => Complex.exp (Complex.I*(f p:ℂ)))
    exact hExp.comp (hI.mul hc)
  · change ContDiff ℝ k (fun _ : ℝ × Vec => (0:ℂ))
    exact contDiff_const
  · change ContDiff ℝ k (fun _ : ℝ × Vec => (0:ℂ))
    exact contDiff_const
  · change ContDiff ℝ k (fun (p : ℝ × Vec) => Complex.exp (-Complex.I*(f p:ℂ)))
    exact hExp.comp (hnI.mul hc)

theorem reference_coordinate_contDiff (eps:ℝ) (k:ℕ) (d:Fin 4) (i j:Fin 2):
    ContDiff ℝ k (fun p : (ℝ × Vec) => ((forwardReferenceLink eps p.1 d p.2:U):NativePTransitions947.Mat) i j):=by
  have hx(a:Fin 4):ContDiff ℝ k (fun (p : ℝ × Vec) => p.2 a):=(contDiff_apply ℝ ℝ a).comp contDiff_snd
  have hh:ContDiff ℝ k (fun (p : ℝ × Vec) => p.1):=contDiff_fst
  have hπ:ContDiff ℝ k (fun (_ : ℝ × Vec) => Real.pi):=contDiff_const
  have h2:ContDiff ℝ k (fun (_ : ℝ × Vec) => (2:ℝ)):=contDiff_const
  fin_cases d
  · exact forward_phase_smooth eps k i j
  · change ContDiff ℝ k (fun (p : ℝ × Vec) => diagonalRotation (p.1*Real.pi*p.2 0) i j)
    exact diagonal_phase_smooth k _ ((hh.mul hπ).mul (hx 0)) i j
  · change ContDiff ℝ k (fun _ : ℝ × Vec => (1:NativePTransitions947.Mat) i j)
    exact contDiff_const
  · change ContDiff ℝ k (fun (p : ℝ × Vec) => diagonalRotation (p.1*2*Real.pi*p.2 2) i j)
    exact diagonal_phase_smooth k _ (((hh.mul h2).mul hπ).mul (hx 2)) i j

theorem reference_zero (eps:ℝ) (d:Fin 4) (x:Vec):
    ((forwardReferenceLink eps 0 d x:U):NativePTransitions947.Mat)=1:=by
  fin_cases d
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [forwardReferenceLink,cayleyU,cayleyMat,cayleyDiag,cayleyOff,cayleyDen]
  · change ((diagonalU (0*Real.pi*x 0):U):NativePTransitions947.Mat)=1
    rw [zero_mul,zero_mul,diagonalU_zero]
    rfl
  · rfl
  · change ((diagonalU (0*2*Real.pi*x 2):U):NativePTransitions947.Mat)=1
    rw [zero_mul,zero_mul,zero_mul,diagonalU_zero]
    rfl

end
end XuGap.NativeMagneticJointLinkSmooth947
#print axioms XuGap.NativeMagneticJointLinkSmooth947.forward_phase_value
#print axioms XuGap.NativeMagneticJointLinkSmooth947.forward_phase_smooth
#print axioms XuGap.NativeMagneticJointLinkSmooth947.diagonal_phase_smooth
#print axioms XuGap.NativeMagneticJointLinkSmooth947.reference_coordinate_contDiff
#print axioms XuGap.NativeMagneticJointLinkSmooth947.reference_zero
