import XuGap.ActualGraphConverges
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H)
theorem ActualGraphConverges.eventualEq {D F:ℕ→Module.End ℂ S.resolution.smooth} {A B:Module.End ℂ S.resolution.smooth}
    (hD:ActualGraphConverges S D A) (hF:ActualGraphConverges S F B)
    (h:∀ᶠ n in atTop,D n=F n):A=B:=by
  ext v
  have he:(fun n=>(D n v:H))=ᶠ[atTop](fun n=>(F n v:H)):=h.mono fun n hn=>by change (D n v:H)=(F n v:H);rw [hn]
  exact tendsto_nhds_unique ((ActualGraphConverges.norm S hD v).congr' he) (ActualGraphConverges.norm S hF v)
theorem ActualGraphConverges.formalAdjoint {D F:ℕ→Module.End ℂ S.resolution.smooth} {A B:Module.End ℂ S.resolution.smooth}
    (hD:ActualGraphConverges S D A) (hF:ActualGraphConverges S F B)
    (h:∀ᶠ n in atTop,∀ u v:S.resolution.smooth,⟪(D n u:H),(v:H)⟫_ℂ=⟪(u:H),(F n v:H)⟫_ℂ)
    (u v:S.resolution.smooth):⟪(A u:H),(v:H)⟫_ℂ=⟪(u:H),(B v:H)⟫_ℂ:=by
  have h1: Tendsto (fun n=>⟪(D n u:H),(v:H)⟫_ℂ) atTop (𝓝 ⟪(A u:H),(v:H)⟫_ℂ):=
    (ActualGraphConverges.norm S hD u).inner tendsto_const_nhds
  have h2:Tendsto (fun n=>⟪(u:H),(F n v:H)⟫_ℂ) atTop (𝓝 ⟪(u:H),(B v:H)⟫_ℂ):=
    tendsto_const_nhds.inner (ActualGraphConverges.norm S hF v)
  exact tendsto_nhds_unique (h1.congr' (h.mono fun n hn=>hn u v)) h2
theorem ActualGraphConverges.gradedComm {D F:ℕ→Module.End ℂ S.resolution.smooth} {A B:Module.End ℂ S.resolution.smooth}
    (hD:ActualGraphConverges S D A) (hF:ActualGraphConverges S F B)
    (hU:ActualUniformSeminormRegular S D) (hV:ActualUniformSeminormRegular S F)
    (c:ℂ) (h:∀ᶠ n in atTop,D n*F n=c • (F n*D n)):A*B=c • (B*A):=
  ActualGraphConverges.eventualEq S (ActualGraphConverges.mul S hD hF hU)
    (ActualGraphConverges.smul S (ActualGraphConverges.mul S hF hD hV) c) h
theorem ActualGraphConverges.oddDiff {D:ℕ→Module.End ℂ S.resolution.smooth} {A:Module.End ℂ S.resolution.smooth}
    (hD:ActualGraphConverges S D A) (hU:ActualUniformSeminormRegular S D)
    (Q:Module.End ℂ S.resolution.smooth) (hQ:ActualSeminormRegular S Q):
    ActualGraphConverges S (fun n=>oddDiff Q (D n)) (oddDiff Q A):=
  ActualGraphConverges.sub S
    (ActualGraphConverges.mul S (ActualGraphConverges.constant S Q) hD (ActualUniformSeminormRegular.constant S Q hQ))
    (ActualGraphConverges.mul S hD (ActualGraphConverges.constant S Q) hU)
#print axioms XuGap.ActualGraphConverges.eventualEq
#print axioms XuGap.ActualGraphConverges.formalAdjoint
#print axioms XuGap.ActualGraphConverges.gradedComm
#print axioms XuGap.ActualGraphConverges.oddDiff
end XuGap
