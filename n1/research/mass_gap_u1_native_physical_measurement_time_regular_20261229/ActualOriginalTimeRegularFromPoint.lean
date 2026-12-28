import XuGap.ActualOriginalTimeFamilyFromRaw
import XuGap.ActualPointWindowEq13

noncomputable section
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S : JointSpectrum H} (X : ContinuumSector S L ι)
  (U : Ultrafilter ℕ) (e : ℕ → ℝ) (hp : ∀ n,0<e n)
theorem actualOriginalTimeRead_regularFromPoint
    (i : ι) (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ)) (a:ℕ→ℂ)
    (d:ℕ) (C:ℝ) (hC:0≤C)
    (hGrowth:∀ n j k:ℕ,‖a n • physicalPoint (X.fields.form i) (e n*(2+(j:ℝ)+k)) 0‖≤
      C*(1+(j:ℝ)+k)^d)
    (hStrong:∀ r, ActualRawLinearShell S U e (actualOriginalTimeReadFamily X e i f a r))
    (hF : OriginalRowModel S e hp (actualScaledReadF X e i f a)) :
    EnergyRegular (actualN (actualJointSpectrum U S e (fun n=>(hp n).le) hp))
      ((actualRowRapid U S e hp (actualScaledReadF X e i f a) hF).linear _) := by
  apply actualOriginalTimeRead_family_regular X U e hp i f hf a (fun _=>d) _ hStrong hF
  intro r
  exact actualPointGrowth_rawEq13 X e hp i a _ (actualTimeDiffIter_compact f hf r) d hC hGrowth
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalTimeRead_regularFromPoint
end ActualUltraPreHilbert
end XuGap
