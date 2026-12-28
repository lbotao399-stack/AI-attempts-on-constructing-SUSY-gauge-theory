import XuGap.NativeSignedReferenceMatrix947
namespace XuGap.NativeSignedReferenceMatrixSmooth947
noncomputable section
open scoped Matrix
open XuGap.NativePTransitions947 XuGap.NativeMagneticJointLinkSmooth947
open XuGap.NativeMagneticSampling947 XuGap.MagneticMixedDerivatives947
open XuGap.NativeSignedReferenceMatrix947 XuGap.ActualMagneticSignedPaths

theorem signedReferenceMatrix_coordinate_smooth (eps:ℝ) (k:ℕ) (a:Step) (i j:Fin 2):
    ContDiff ℝ k (fun (p : ℝ × Vec) => signedReferenceMatrix eps p.1 p.2 a i j):=by
  rcases a with ⟨d,b⟩
  cases b
  · let F : (ℝ × Vec) → ℂ:=fun p=>((forwardReferenceLink eps p.1 d p.2:U):NativePTransitions947.Mat) i j
    let G : (ℝ × Vec) → (ℝ × Vec):=fun p=>(p.1,p.2-p.1 • e d)
    have hf:ContDiff ℝ k F:=reference_coordinate_contDiff eps k d i j
    have hh:ContDiff ℝ k (fun (p : ℝ × Vec) => p.1):=contDiff_fst
    have hx:ContDiff ℝ k (fun (p : ℝ × Vec) => p.2):=contDiff_snd
    have he:ContDiff ℝ k (fun (_ : ℝ × Vec) => e d):=contDiff_const
    have hg:ContDiff ℝ k G:=hh.prodMk (hx.sub (hh.smul he))
    have ht:ContDiff ℝ k (F ∘ G):=hf.comp hg
    simpa only [signedReferenceMatrix,Bool.false_eq_true,if_false,Function.comp_def,F,G] using ht
  · change ContDiff ℝ k (fun (p : ℝ × Vec) => star (((forwardReferenceLink eps p.1 d p.2:U):NativePTransitions947.Mat) j i))
    exact Complex.conjCLE.contDiff.comp (reference_coordinate_contDiff eps k d j i)

end
end XuGap.NativeSignedReferenceMatrixSmooth947
#print axioms XuGap.NativeSignedReferenceMatrixSmooth947.signedReferenceMatrix_coordinate_smooth
