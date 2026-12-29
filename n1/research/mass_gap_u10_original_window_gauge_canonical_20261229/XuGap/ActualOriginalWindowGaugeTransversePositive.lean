import XuGap.ActualOriginalWindowGaugeCutBlocks
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix
variable {a m r:Type} [Fintype a] [Fintype m] [Fintype r]
/-- Original transverse Hessian is strictly positive from the exact
physical gradient nullspace and injectivity of the same actual
transverse/root chart. No separate transverse covariance positivity
assumption. -/
theorem actualWindowGaugeTransversePositive
    (Kf:Matrix a a ℝ) (V:Matrix a m ℝ) (G:Matrix a r ℝ)
    (hKf:Kf.PosSemidef) (hg:Kf*G=0)
    (hker:∀u:a→ℝ,originalRealQuadratic944 Kf u=0→∃ f:r→ℝ,u=G.mulVec f)
    (hVG:Function.Injective (fun z:(m→ℝ)×(r→ℝ)=>V.mulVec z.1+G.mulVec z.2)):
    (V.transpose*Kf*V).PosDef:=by
  have hs:Kf.transpose=Kf:=by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hKf.1
  constructor
  · change (V.transpose*Kf*V)ᴴ=_
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_mul,Matrix.transpose_mul,
      Matrix.transpose_transpose,hs,Matrix.mul_assoc]
  · intro v hv
    have he:=actualWindowFineQuadraticRoot Kf V G hs hg v 0
    simp only [Matrix.mulVec_zero,add_zero] at he
    change 0<originalRealQuadratic944 (V.transpose*Kf*V) v
    rw [←he]
    have hn:0≤originalRealQuadratic944 Kf (V.mulVec v):=hKf.2 _
    apply lt_of_le_of_ne hn
    intro hz
    obtain ⟨f,hf⟩:=hker _ hz.symm
    have heq:V.mulVec v+G.mulVec (0:r→ℝ)=V.mulVec (0:m→ℝ)+G.mulVec f:=by
      simpa using hf
    have heq':(v,(0:r→ℝ))=((0:m→ℝ),f):=hVG heq
    exact hv (congrArg Prod.fst heq')
#print axioms actualWindowGaugeTransversePositive
end
end XuGap
