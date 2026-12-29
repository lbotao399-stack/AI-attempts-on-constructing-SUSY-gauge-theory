import XuGap.OriginalU11RawMomentumRegular851
import XuGap.OriginalU11RawCutDerivative851
namespace XuGap.NativeSchwartz
noncomputable section
open Filter Topology
open scoped InnerProductSpace
variable {H V:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [AddCommGroup V] [Module ℂ V] (S:JointSpectrum H)
 (L:V→ₗ[ℂ]S.resolution.smooth) (P:Fin 4→Module.End ℂ V)
 (Q B:Fin 2→Module.End ℂ V)

def originalU11RawFluxFromActual851
    (hGraph:OriginalWordGraphDense851 S (LinearMap.range L))
    (hDense:DenseRange (fun v:V=>(L v:H)))
    (hTime:∀ u v:V,HasDerivAt
      (fun t:ℝ=>⟪(L u:H),S.U (t•coordinateAxis 0) (L v)⟫_ℂ)
      (Complex.I*⟪(L u:H),(L (P 0 v):H)⟫_ℂ) 0)
    (hPAdj:∀ j u v,⟪(L (P j u):H),(L v:H)⟫_ℂ=⟪(L u:H),(L (P j v):H)⟫_ℂ)
    (hAdj:∀ i u v,⟪(L (Q i u):H),(L v:H)⟫_ℂ=⟪(L u:H),(L (B i v):H)⟫_ℂ)
    (hMix:∀ i j w,L (Q i (B j w)+B j (Q i w))=(2:ℂ)•L (originalRawWordBispinor851 P i j w))
    (hQQ:∀ i j w,L (Q i (Q j w)+Q j (Q i w))=0)
    (hBB:∀ i j w,L (B i (B j w)+B j (B i w))=0)
    (hPQ:∀ j i w,L (P j (Q i w))=L (Q i (P j w)))
    (hPB:∀ j i w,L (P j (B i w))=L (B i (P j w))) : OriginalU11RawFlux851 (V:=V) S := by
  have hH := originalU11RawEnergyWeakRead851 S L (P 0) hDense hTime
  have hReg := originalU11RawChargesRegular851 S L P Q B hAdj hMix hH (hPQ 0) (hPB 0)
  exact {
    read:=L
    graphDense:=hGraph
    p:=P
    q:=Q
    bar:=B
    pAdj:=hPAdj
    adj:=hAdj
    mixed:=hMix
    qq:=hQQ
    bb:=hBB
    pq:=hPQ
    pb:=hPB
    pReg:=originalRawMomentumFromCharges851 S L P Q B hMix (fun i=>(hReg i).1) (fun i=>(hReg i).2)
    qReg:=fun i=>(hReg i).1
    bReg:=fun i=>(hReg i).2
  }

theorem originalU11RawPhysicalGeneratorsFromWords851
    (K:OriginalU11RawFlux851 (V:=V) S) (j:Fin 4)
    (hRaw:∀ w:V,HasDerivAt
      (fun t:ℝ=>S.U (t•coordinateAxis j) (K.read w))
      (Complex.I • (if j=0 then (K.read (K.p j w):H) else -(K.read (K.p j w):H))) 0):
    IsTranslationGenerator S j ((K.physicalLower S).P j) := by
  let A:=originalRawP851 S K j
  let G:= (K.physicalLower S).P j
  have hG : G=(if j=0 then A else -A) := rfl
  have hA:ActualSeminormRegular S A:=(K.wordFlux S).pReg j
  have hReg:ActualSeminormRegular S G:=by
    rw [hG]
    split_ifs
    · exact hA
    · have hh:=ActualSeminormRegular.smul S hA (-1:ℂ)
      rw [show (-1:ℂ)•A = -A from neg_one_smul ℂ A] at hh
      exact hh
  have hRead (w:V):(G (K.read w):H)=
      (if j=0 then (K.read (K.p j w):H) else -(K.read (K.p j w):H)) := by
    rw [hG]
    split_ifs <;> simp [A,originalRawP_read851,LinearMap.neg_apply]
  intro e he x
  have hWord (w:V):S.cut e (G (K.read w))=S.read (momentumSymbol j e) (K.read w):=
    originalRawCutDerivative851 S j (K.read w) (G (K.read w)) e (by simpa only [hRead] using hRaw w)
  obtain ⟨k,C,hC,hb⟩:=hReg 2
  obtain ⟨u,hu⟩:=K.graphDense x (max k 2)
  let f:ℕ→S.resolution.smooth := fun n=>(u n).val
  have hGlim:=originalGraphApprox_map851 S hReg hC hb
    (originalGraphApprox_mono851 S (u:=f) (le_max_left k 2) hu)
  have hId:∀ z:S.resolution.smooth,S.resolution.pieces.p 2 ((1:Module.End ℂ S.resolution.smooth) z)≤
      1*S.resolution.pieces.p 2 z:=by simp
  have hXlim:=originalGraphApprox_map851 S (ActualSeminormRegular.one S) zero_le_one hId
    (originalGraphApprox_mono851 S (u:=f) (le_max_right k 2) hu)
  have hCut: Tendsto (fun n=>S.cut e (G (f n))) atTop (𝓝 (S.cut e (G x))) :=
    (S.cut e).continuous.continuousAt.tendsto.comp hGlim
  have hMom: Tendsto (fun n=>S.read (momentumSymbol j e) (f n)) atTop (𝓝 (S.read (momentumSymbol j e) x)) := by
    simpa using (S.read (momentumSymbol j e)).continuous.continuousAt.tendsto.comp hXlim
  exact tendsto_nhds_unique hCut (hMom.congr' (Eventually.of_forall fun n=>by
    obtain ⟨w,hw⟩:∃ w:V,K.read w=f n:=(u n).property
    change S.read (momentumSymbol j e) (f n)=S.cut e (G (f n))
    rw [←hw]
    exact (hWord w).symm))

#print axioms originalU11RawFluxFromActual851
#print axioms originalU11RawPhysicalGeneratorsFromWords851
end
end XuGap.NativeSchwartz
