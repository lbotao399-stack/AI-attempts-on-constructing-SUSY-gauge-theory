import XuGap.OriginalU11RawFluxCore851
import XuGap.OriginalU11TaggedChargeRead851

/-! The reconstructed word flux is simultaneously the original
physical translation generator and the lower-frame superalgebra.
The empty word is not a newly introduced vacuum. -/
noncomputable section
open Filter Topology
namespace XuGap.NativeSchwartz
variable {H V:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] [AddCommGroup V] [Module ℂ V] (S:JointSpectrum H)
 (K:OriginalU11RawFlux851 (V:=V) S)

theorem OriginalU11RawFlux851.physicalGenerators
    (h : ∀ (j:Fin 4) (v:S.resolution.smooth),
      HasDerivAt (fun t:ℝ=>S.U (t•coordinateAxis j) v)
        (Complex.I • ((if j=0 then originalRawP851 S K j else -(originalRawP851 S K j)) v:H)) 0)
    (j:Fin 4):IsTranslationGenerator S j ((K.physicalLower S).P j):=
  originalLowerAllGenerators851 S ((K.wordFlux S).superalgebra S) h j

theorem OriginalU11RawFlux851.realVacuum (u:V) (hu:K.read (K.p 0 u)=0)
    (i:Fin 2) (b:Bool):originalRealCharge851 (K.physicalLower S) i b (K.read u)=0:=by
  apply originalRealCharge_vacuum851
  change originalLowerP851 ((K.wordFlux S).superalgebra S) 0 (K.read u)=0
  simp [originalLowerP851,OriginalU11WordFlux851.superalgebra,
    OriginalU11RawFlux851.wordFlux,originalRawP_read851,hu]

#print axioms XuGap.NativeSchwartz.OriginalU11RawFlux851.physicalGenerators
#print axioms XuGap.NativeSchwartz.OriginalU11RawFlux851.realVacuum
end XuGap.NativeSchwartz
