import XuGap.OriginalRNLorentzFiniteProduct851
import XuGap.OriginalRNClosureGrade851
namespace XuGap
noncomputable section
open Set Filter Topology Finset
variable {H K L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} {T:JointSpectrum K}
  (P:LorentzAction S L) (p:LorentzAction T L) (g:L)
  (B:ℕ→H→L[ℂ]H) (R:closure (range B)→K→L[ℂ]K)
  (hMul:∀ x y:closure (range B),(x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B))
  (hP:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hMul x y⟩=R x*R y)
  (hAdd:∀ (x y:closure (range B)),(x:H→L[ℂ]H)+(y:H→L[ℂ]H)∈closure (range B))
  (hSmul:∀ (c:ℂ) (x:closure (range B)),c•(x:H→L[ℂ]H)∈closure (range B))
  (hA:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)+(y:H→L[ℂ]H),hAdd x y⟩=R x+R y)
  (hS:∀ (c:ℂ) (x:closure (range B)),R ⟨c•(x:H→L[ℂ]H),hSmul c x⟩=c•R x)
  (hD:∀ x y,dist (R x) (R y)≤dist x y)
  (C D:ActualRNFullFieldRegister S.resolution) (c d:ActualRNFullFieldRegister T.resolution)
  (hBand:∀ j,OriginalRNReadEq851 B R (S.resolution.band j) (T.resolution.band j))
  (hRead:∀ j,OriginalRNReadEq851 B R (C.cols j) (c.cols j))
  (hReadD:∀ j,OriginalRNReadEq851 B R (D.cols j) (d.cols j))
  (hU:OriginalRNReadEq851 B R (originalRNLorentzBounded851 P g) (originalRNLorentzBounded851 p g))
  (hC:∀ j,C.cols j*S.resolution.band j=C.cols j)
  (hc:∀ j,c.cols j*T.resolution.band j=c.cols j)
  (hPhys:∀ v:S.resolution.smooth,P.transform g (C.act v)=D.act (P.transform g v))

include hMul hP hAdd hSmul hA hS hBand hReadD hU in
omit [CompleteSpace H] [CompleteSpace K] in
theorem originalRNClosureLorentzProductRead851 (j n:ℕ):
    OriginalRNReadEq851 B R (originalRNLorentzProduct851 P D g j n)
       (originalRNLorentzProduct851 p d g j n):=by
  unfold originalRNLorentzProduct851
  apply originalRNReadEq_sum851 B R hAdd hSmul hA hS
  intro k _
  exact originalRNReadEq_mul851 B R hMul hP
    (originalRNReadEq_mul851 B R hMul hP
      (originalRNReadEq_mul851 B R hMul hP (hReadD k) (hBand k)) hU) (hBand j)

include hMul hP hAdd hSmul hA hS hD hBand hRead hReadD hU hC hc hPhys in
/-- For each actually registered Lorentz element, finite enlargement
of its input spectral band gives a bounded product identity on the
same original-to-selected closure. No strong limit of products. -/
theorem originalRNSelectedLorentz851 (j:ℕ) (v:K):
    p.transform g (c.act ⟨T.resolution.band j v,T.resolution.band_smooth j v⟩)=
      d.act (p.transform g ⟨T.resolution.band j v,T.resolution.band_smooth j v⟩):=by
  obtain ⟨K1,hk1,hL1⟩:=P.bounded g
  obtain ⟨K2,hk2,hL2⟩:=p.bounded g
  obtain ⟨n,hn⟩:=exists_nat_gt (max ((1+K1)*(1+(j:ℝ))) ((1+K2)*(1+(j:ℝ))))
  have hn1:(1+K1)*(1+(j:ℝ))<1+n:=by linarith [le_max_left ((1+K1)*(1+(j:ℝ))) ((1+K2)*(1+(j:ℝ)))]
  have hn2:(1+K2)*(1+(j:ℝ))<1+n:=by linarith [le_max_right ((1+K1)*(1+(j:ℝ))) ((1+K2)*(1+(j:ℝ)))]
  have he:=originalRNLorentzCovariantFinite851 P C D g hk1 hL1 j n hn1 hC hPhys
  have h1:=originalRNReadEq_mul851 B R hMul hP hU (hRead j)
  have h2:=originalRNClosureLorentzProductRead851 P p g B R hMul hP hAdd hSmul hA hS D d hBand hReadD hU j n
  have h3:=originalRNReadEq_sub851 B R hAdd hSmul hA hS h1 h2
  have hN:=originalRNReadEq_norm851 B R hSmul hS hD h3
  rw [he,sub_self,norm_zero] at hN
  have hEq:=sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hN (norm_nonneg _)))
  have hcv:c.cols j (T.resolution.band j v)=c.cols j v:=
    congrArg (fun E:K→L[ℂ]K=>E v) (hc j)
  apply Subtype.ext
  change (p.motion g).W (c.act ⟨T.resolution.band j v,T.resolution.band_smooth j v⟩)=_
  rw [c.onBand,hcv,originalRNLorentzBandFinite851 p d g hk2 hL2 j n hn2]
  exact congrArg (fun E:K→L[ℂ]K=>E v) hEq

#print axioms originalRNClosureLorentzProductRead851
#print axioms originalRNSelectedLorentz851
end
end XuGap
