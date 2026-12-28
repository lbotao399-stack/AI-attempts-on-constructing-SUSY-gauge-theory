import XuGap.ActualOriginalTimeRegularFromPoint
import XuGap.ActualPhysicalLocalMeasurementFromNative

noncomputable section
open Set Metric Filter
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S : JointSpectrum H} (X : ContinuumSector S L ι)
  (U : Ultrafilter ℕ) (e : ℕ → ℝ) (hp : ∀ n,0<e n)
variable (i : ι) (a : ℝ) (w : WardLocality X.fields) (f₀ : ShortSeed (1/16))

omit [CompleteSpace H] in
theorem actualNativeRow_regular_eq
    (F G:ℕ→Module.End ℂ S.resolution.smooth) (h:F=G)
    (HF:OriginalRowModel S e hp F) (HG:OriginalRowModel S e hp G)
    (hr:EnergyRegular (actualN (actualJointSpectrum U S e (fun n=>(hp n).le) hp))
      ((actualRowRapid U S e hp G HG).linear _)) :
    EnergyRegular (actualN (actualJointSpectrum U S e (fun n=>(hp n).le) hp))
      ((actualRowRapid U S e hp F HF).linear _) := by
  subst G
  rw [actualNativeRow_model_irrel U S e hp F HF HG]
  exact hr

include w in
set_option maxHeartbeats 1800000 in
theorem actualPhysicalLocalMeasurement_fromShell
    (hGrowth : ∃ d:ℕ,∃ C:ℝ,0≤C ∧
      ∀ j:ι,j=i ∨ j=X.fields.conjugate i → ∀ n k l:ℕ,
        ‖(↑((e n)^(-a)):ℂ) • physicalPoint (X.fields.form j) (e n*(2+(k:ℝ)+l)) 0‖≤
          C*(1+(k:ℝ)+l)^d)
    (hStrong : ∀ (f:SpaceTest) (η:ℝ),0<η→η≤1→NativeSchwartz.LocalTest η f →
      ∀ r:ℕ,
      ActualRawLinearShell S U e (actualOriginalTimeReadFamily X e i f (fun n=>↑((e n)^(-a))) r) ∧
      ActualRawLinearShell S U e (actualOriginalTimeReadFamily X e (X.fields.conjugate i)
        (actualConjugateSpaceTest f) (fun n=>↑((e n)^(-a))) r)) :
    let T:=actualJointSpectrum U S e (fun n=>(hp n).le) hp
    let G:=actualNativeSuperalgebra X e hp U
    let grade:=actualNativeGrading X e hp U
    let pCut:EnergyCut (G.P 0) T.cut:=(actualNativeSuperalgebra_generators X e hp U 0).cutoff
    ActualPhysicalLocalMeasurement X U e hp i a G grade pCut f₀ (actualSlopeCost f₀.f) := by
  apply actualPhysicalLocalMeasurement_fromNative X U e hp i a w f₀
  intro f η hη hη' hf LL hLF hLG
  let c:ℕ→ℂ:=fun n=>↑((e n)^(-a))
  let g:=actualConjugateSpaceTest f
  have hCplx (n:ℕ) : star (c n)=c n := Complex.conj_ofReal _
  obtain ⟨hfc,hRf⟩:=actualDiamond_support_radius η f hf
  have hg:HasCompactSupport (⇑g:Momentum→ℂ):=by
    change IsCompact (tsupport (⇑(actualConjugateSpaceTest f):Momentum→ℂ))
    rw [actualConjugateSpaceTest_tsupport f]
    exact hfc
  obtain ⟨d,C,hC,hgrows⟩:=hGrowth
  have hGF : LL.G=actualScaledReadF X e (X.fields.conjugate i) g c := by
    rw [hLG]
    funext n
    unfold actualScaledReadG actualScaledReadF
    rw [hCplx]
  refine ⟨?_,?_⟩
  · rw [LL.act_eqRow U S e hp (LL.rowF S e hp)]
    let HF:=actualOriginalRowModel_fromRawEq13 S e hp (actualScaledReadF X e i f c) d
      (actualPointGrowth_rawEq13 X e hp i c f hfc d hC (hgrows _ (Or.inl rfl)))
    exact actualNativeRow_regular_eq U e hp LL.F _ hLF (LL.rowF S e hp) HF
      (actualOriginalTimeRead_regularFromPoint X U e hp i f hfc c d C hC
      (hgrows i (Or.inl rfl)) (fun r=>(hStrong f η hη hη' hf r).1) HF)
  · rw [LL.back_eqRow U S e hp (LL.rowG S e hp)]
    let HG:=actualOriginalRowModel_fromRawEq13 S e hp (actualScaledReadF X e (X.fields.conjugate i) g c) d
      (actualPointGrowth_rawEq13 X e hp (X.fields.conjugate i) c g hg d hC (hgrows _ (Or.inr rfl)))
    exact actualNativeRow_regular_eq U e hp LL.G _ hGF (LL.rowG S e hp) HG
      (actualOriginalTimeRead_regularFromPoint X U e hp (X.fields.conjugate i) g hg c d C hC
      (hgrows _ (Or.inr rfl)) (fun r=>(hStrong f η hη hη' hf r).2) HG)

#print axioms XuGap.ActualUltraPreHilbert.actualNativeRow_regular_eq
#print axioms XuGap.ActualUltraPreHilbert.actualPhysicalLocalMeasurement_fromShell
end ActualUltraPreHilbert
end XuGap
