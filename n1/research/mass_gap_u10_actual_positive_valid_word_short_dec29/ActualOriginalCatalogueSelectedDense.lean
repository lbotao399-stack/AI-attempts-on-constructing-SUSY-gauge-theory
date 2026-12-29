import XuGap.ActualOriginalCataloguePrefix
import XuGap.ActualCommonRNTrueGeneratedFromActualWordReads
namespace XuGap.NativeSchwartz
noncomputable section
open Set Filter Topology MeasureTheory
variable {H ι J Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Encodable J] [Nonempty J] {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
 [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
 (M:ι→OriginalU06HeatFamily851 S) (b:J→ι)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hLin:∀ i,∃ A:Finset J,∃ c:J→ℂ,∀ u v:S.resolution.smooth,
    (F.form i).read 0 u v=∑ j∈A,c j*(F.form (b j)).read 0 u v)
 (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
 (hGround:S.cut 0 F.vacuum=F.vacuum)
 (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
 (f:ℕ→SpaceTest) (hf:∀ n,HasCompactSupport (⇑(f n):Momentum→ℂ))
 (hF:∀ g:SpaceTest,HasCompactSupport (⇑g:Momentum→ℂ)→
      ∃ e:ℕ→ℕ,Tendsto (fun n=>f (e n)) atTop (𝓝 g))
 (odd:ℕ→H) (D:ℕ→H→L[ℂ]H)
local notation "v" => actualOriginalCatalogueWordRoster F b f hf
local notation "w" => actualCombinedSourceRoster (F.vacuum:H) v odd D
local notation "a" => actualOriginalCombinedPrefixIndex (J:=J)
include hM hLin hDense hGround hTrans hF in
set_option maxHeartbeats 1200000 in
/-- Physical selected catalogue action alone, on the same actual vacuum
and the actual RN word indices, implies full generated Hilbert density. -/
theorem actualOriginalCatalogueSelectedDense_ae:
    ∀ᵐ x ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w x,
      let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) x
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      letI:=actualGramFiber_complete G h.1 h.2
      ∀ T:JointSpectrum (actualGramFiber G h.1 h.2),
      ∀ F0:ContinuumFields T.resolution ι,
      ∀ A0:ℕ→F0.fields univ,
      ∀ hv:∀ l,T.resolution.Rapid (actualGramFiberBasis G h.1 h.2 (a l)),
      ((F0.vacuum:actualGramFiber G h.1 h.2)=actualGramFiberBasis G h.1 h.2 0)→
      (∀ n l,((A0 n).val.act ⟨actualGramFiberBasis G h.1 h.2 (a l),hv l⟩:actualGramFiber G h.1 h.2)=
        actualGramFiberBasis G h.1 h.2 (a (n::l)))→
      Dense (↑(F0.generated.map T.resolution.smooth.subtype):Set (actualGramFiber G h.1 h.2)):=by
  have hV:=actualOriginalCatalogueWordRoster_dense F b M hM hLin f hf hF hDense
  have hE:=actualCombinedSourceRoster_exprDense (F.vacuum:H) v odd D hV
  have hIndex:=actualOriginalCombinedWordCode_read F b f hf odd D
  have hAdd:=actualCombinedSourceRoster_add (F.vacuum:H) v odd D
  have hScale:=actualCombinedSourceRoster_scale (F.vacuum:H) v odd D
  have hT:=actualRNTrueGeneratedFromActualWordReads_ae p P hDense hGround hTrans w
    actualCombinedExprIndex actualRNWordExprEnum a (actualOriginalCatalogueWordCodes (J:=J)) hIndex hAdd hScale hE
  filter_upwards [hT,actualRNGramFiberLinear_ae p P hDense hGround hTrans w] with x hx hl
  intro h
  dsimp only
  let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) x
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  letI:=actualGramFiber_complete G h.1 h.2
  intro T F0 A0 hv h0 hs
  have hOne:actualRatComplex ((1,0):ℚ×ℚ)=1:=by
    apply Complex.ext
    · change (((1:ℚ):ℝ)) = (1:ℂ).re; norm_num
    · change (((0:ℚ):ℝ)) = (1:ℂ).im; norm_num
  have he:actualRatComplex (1,0)•w 0=w (a []):=by
    rw [hOne,one_smul,actualCombinedSourceRoster_zero,actualOriginalCombinedPrefix_empty F b f hf odd D]
  have hEq:actualGramFiberBasis G h.1 h.2 0=actualGramFiberBasis G h.1 h.2 (a []):=by
    simpa only [hOne,one_smul] using (hl h).2 _ _ (1,0) he
  exact hx h T F0 A0 hv (h0.trans hEq) hs
#print axioms actualOriginalCatalogueSelectedDense_ae
end
end XuGap.NativeSchwartz
