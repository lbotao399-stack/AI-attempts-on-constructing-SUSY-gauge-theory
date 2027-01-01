import ActualOldRawTaggedLocalBoxPhysical432
import ActualOldNativePathPositiveChord432

/-! Original (10.6): compare one actual raw predictor with the actual
root-to-root physical tree path in one common axial gauge. Endpoint
frame has value one at its actual central root; its single root error
is bounded by the actual full patch sum. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualRepairedGaugeFrame851
noncomputable section
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualOldCommonFrameTransportCompare432(Q P gy gz cy cz:SU2):
    chord (Q*P⁻¹)≤chord (cy⁻¹*gy⁻¹)+chord (cy⁻¹*Q*cz)+
      chord (cz⁻¹*gz⁻¹)+chord (gy*P*gz⁻¹):=by
  rw [←nativeChordConjugate gy (Q*P⁻¹)]
  have h:gy*(Q*P⁻¹)*gy⁻¹=(gy*cy)*(cy⁻¹*Q*cz)*(cz⁻¹*gz⁻¹)*(gy*P*gz⁻¹)⁻¹:=by group
  rw [h]
  have h1:=nativeChordMul (gy*cy) (cy⁻¹*Q*cz)
  have h2:=nativeChordMul ((gy*cy)*(cy⁻¹*Q*cz)) (cz⁻¹*gz⁻¹)
  have h3:=nativeChordMul (((gy*cy)*(cy⁻¹*Q*cz))*(cz⁻¹*gz⁻¹)) (gy*P*gz⁻¹)⁻¹
  rw [nativeChordInv] at h3
  have he:chord (gy*cy)=chord (cy⁻¹*gy⁻¹):=by rw [←mul_inv_rev,nativeChordInv]
  linarith

variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {J:ℕ}
variable (G:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) J)

theorem actualOldRawRootFrameError432(U:Config n)(a:Site m→TagA)(y:Site m)
    (g:Site n→SU2)(c:SU2)(Hcap:ℝ)
    (hFrame:(∑i:Patch,chord (c⁻¹*rawSelectedFrame432 G U a y i*(g (G.site y i))⁻¹))≤Hcap):
    chord (c⁻¹*(g (G.site y (G.root y)))⁻¹)≤Hcap:=by
  have hcap:chord (c⁻¹*rawSelectedFrame432 G U a y (G.root y)*
    (g (G.site y (G.root y)))⁻¹)≤Hcap:=
    (Finset.single_le_sum (fun i _=>Real.sqrt_nonneg _) (Finset.mem_univ (G.root y))).trans hFrame
  simpa [rawSelectedFrameRoot432] using hcap

theorem actualOldRawRootPathCompare432(U:Config n)(a:Site m→TagA)(b:Link m→TagB)
    (hδ:G.δQ≤1)(e:Link m)(g:Site n→SU2)(c:Site m→SU2)(γ:List Step)
    (hEnd:endSigned (G.site e.1 (G.root e.1)) γ=G.site (advance e.1 e.2)
      (G.root (advance e.1 e.2)))
    (Hf Hq Hp:ℝ)
    (hFrame:∀y∈({e.1,advance e.1 e.2}:Finset (Site m)),
      (∑i:Patch,chord ((c y)⁻¹*rawSelectedFrame432 G U a y i*(g (G.site y i))⁻¹))≤Hf)
    (hQ:chord ((c e.1)⁻¹*rawPredictor432 G U a b hδ e*c (advance e.1 e.2))≤Hq)
    (hPath:actualOldRoutePositiveChord432 (gaugeFrame g U) (G.site e.1 (G.root e.1)) γ≤Hp):
    chord (rawPredictor432 G U a b hδ e*(signedTransport U (G.site e.1 (G.root e.1)) γ)⁻¹)≤
      2*Hf+Hq+Hp:=by
  have h1:=actualOldRawRootFrameError432 G U a e.1 g (c e.1) Hf (hFrame _ (by simp))
  have h2:=actualOldRawRootFrameError432 G U a (advance e.1 e.2) g (c (advance e.1 e.2)) Hf (hFrame _ (by simp))
  have hp:chord (g (G.site e.1 (G.root e.1))*signedTransport U (G.site e.1 (G.root e.1)) γ*
      (g (G.site (advance e.1 e.2) (G.root (advance e.1 e.2))))⁻¹)≤Hp:=by
    rw [←hEnd,←gaugeFrameRoute]
    exact (actualOldRoutePositiveChordBound432 _ _ _).trans hPath
  have h:=actualOldCommonFrameTransportCompare432 (rawPredictor432 G U a b hδ e)
    (signedTransport U (G.site e.1 (G.root e.1)) γ)
    (g (G.site e.1 (G.root e.1))) (g (G.site (advance e.1 e.2) (G.root (advance e.1 e.2))))
    (c e.1) (c (advance e.1 e.2))
  linarith

end
end Step17Source.Occupied.Marked
