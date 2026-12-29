import XuGap.OriginalRNSelectedLorentz851
namespace XuGap
noncomputable section
open Filter Topology Finset
variable {H L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (A:LorentzAction S L)
 (C D:ActualRNFullFieldRegister S.resolution)
 {g:L} {a:ℕ→L} (h:Tendsto a atTop (𝓝 g)) (Dseq:ℕ→ActualRNFullFieldRegister S.resolution)
 (hCols:∀ k,Tendsto (fun i=>(Dseq i).cols k) atTop (𝓝 (D.cols k)))

include h hCols in
/-- A registered dense-group approximation pays all group elements:
on each fixed input band choose one finite output-band enlargement
for a common local energy Lipschitz bound. Strong convergence of the
unitaries and norm convergence of each varying physical column suffice. -/
theorem originalRNSelectedLorentzLimit851 {K:ℝ} (hK:0≤K)
    (hL:EnergyLipschitz (A.momentum g) K)
    (hLa:∀ i,EnergyLipschitz (A.momentum (a i)) K)
    (j:ℕ) (v:H)
    (hCov:∀ i,A.transform (a i) (C.act ⟨S.resolution.band j v,S.resolution.band_smooth j v⟩)=
      (Dseq i).act (A.transform (a i) ⟨S.resolution.band j v,S.resolution.band_smooth j v⟩)):
    A.transform g (C.act ⟨S.resolution.band j v,S.resolution.band_smooth j v⟩)=
      D.act (A.transform g ⟨S.resolution.band j v,S.resolution.band_smooth j v⟩):=by
  obtain ⟨n,hn⟩:=exists_nat_gt ((1+K)*(1+(j:ℝ)))
  have hn':(1+K)*(1+(j:ℝ))<1+n:=by linarith
  let V:S.resolution.smooth:=⟨S.resolution.band j v,S.resolution.band_smooth j v⟩
  let x: H:=(C.act V:H)
  have hl:Tendsto (fun i=>(A.motion (a i)).W x) atTop (𝓝 ((A.motion g).W x)):=
    (A.continuous x).continuousAt.tendsto.comp h
  have hr:Tendsto (fun i=>originalRNLorentzProduct851 A (Dseq i) (a i) j n v)
      atTop (𝓝 (originalRNLorentzProduct851 A D g j n v)):=by
    simp only [originalRNLorentzProduct851,ContinuousLinearMap.sum_apply,ContinuousLinearMap.mul_apply]
    apply tendsto_finset_sum
    intro k _
    have hv:= (S.resolution.band k).continuous.continuousAt.tendsto.comp
      ((A.continuous (S.resolution.band j v)).continuousAt.tendsto.comp h)
    have hc:= (hCols k).prodMk_nhds hv
    exact (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp hc
  have he:∀ i,(A.motion (a i)).W x=originalRNLorentzProduct851 A (Dseq i) (a i) j n v:=by
    intro i
    exact (congrArg Subtype.val (hCov i)).trans (originalRNLorentzBandFinite851 A (Dseq i) (a i) hK (hLa i) j n hn' v)
  apply Subtype.ext
  change (A.motion g).W x=(D.act (A.transform g V):H)
  rw [originalRNLorentzBandFinite851 A D g hK hL j n hn']
  exact tendsto_nhds_unique hl (hr.congr fun i=>(he i).symm)

#print axioms originalRNSelectedLorentzLimit851
end
end XuGap
