import ActualOldHeldUsedOrthogonalPhysicalIntegral432
import ActualOldPhysicalExteriorReferenceIntegralMove432

/-! Exact same original normalized complex Used density under
a physical anti-linear signed action: beta also conjugates.
The scalar law cannot be silently made real on a complex
fit neighborhood. At real beta this reduces to conjugating
the actual observer. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 Step17Source.Occupied.HardTwo
open Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {J:Type}[Fintype J][DecidableEq J]

theorem actualOldUsedComplexPartitionConj432(Q:Matrix J J ℝ)(β:ℂ)
    (hInt:Integrable (fun x:J→ℝ=>Complex.exp (-β*(originalRealQuadratic944 Q x:ℂ)/2)) volume):
    originalComplexPartition944 Q (star β)=star (originalComplexPartition944 Q β):=by
  unfold originalComplexPartition944
  rw [←actualOldPhysicalComplexConjIntegral432 volume _ hInt]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [←Complex.exp_conj,map_div₀,map_mul,map_neg]

theorem actualOldUsedComplexDensityConj432(Q:Matrix J J ℝ)(β:ℂ)
    (hInt:Integrable (fun x:J→ℝ=>Complex.exp (-β*(originalRealQuadratic944 Q x:ℂ)/2)) volume)
    (z:J→ℝ):
    actualComplexDensity Q (star β) z=star(actualComplexDensity Q β z):=by
  unfold actualComplexDensity
  rw [actualOldUsedComplexPartitionConj432 Q β hInt]
  simp [←Complex.exp_conj,map_div₀,map_inv₀,map_mul,map_neg]

theorem actualOldUsedOrthogonalConjDensity432(Q Q':Matrix J J ℝ)
    (O:Matrix J J ℝ)(hO:O.transpose*O=1)
    (hQ:O.transpose*Q'*O=Q)(β:ℂ)
    (hInt:Integrable (fun x:J→ℝ=>Complex.exp (-β*(originalRealQuadratic944 Q x:ℂ)/2)) volume)
    (z:J→ℝ):
    actualComplexDensity Q' (star β) (O.toLin' z)=star(actualComplexDensity Q β z):=by
  rw [actualOldUsedOrthogonalDensity432 Q Q' O hO hQ,actualOldUsedComplexDensityConj432 Q β hInt]

theorem actualOldUsedOrthogonalConjWholeIntegral432(Q Q':Matrix J J ℝ)
    (O:Matrix J J ℝ)(hO:O.transpose*O=1)
    (hQ:O.transpose*Q'*O=Q)(β:ℂ)
    (hZ:Integrable (fun x:J→ℝ=>Complex.exp (-β*(originalRealQuadratic944 Q x:ℂ)/2)) volume)
    (F G F' G':(J→ℝ)→ℂ)
    (hv:∀z,F' (O.toLin' z)*G' (O.toLin' z)=star(F z*G z))
    (hMeas:StronglyMeasurable (fun z=>F' z*G' z*actualComplexDensity Q' (star β) z))
    (hInt:Integrable (fun z=>F z*G z*actualComplexDensity Q β z) volume):
    (∫z,F' z*G' z*actualComplexDensity Q' (star β) z)=
      star(∫z,F z*G z*actualComplexDensity Q β z):=by
  have hd:=actualOldUsedOrthogonalDet432 O hO
  have hn:O.det≠0:=by intro hh;simp [hh] at hd
  have hd':|O.det⁻¹|=1:=by rw [abs_inv,hd,inv_one]
  have hi:=originalCommonComplexChange944 O hn
    (fun z=>F' z*G' z*actualComplexDensity Q' (star β) z) hMeas
  simp_rw [hv,actualOldUsedOrthogonalConjDensity432 Q Q' O hO hQ β hZ,←map_mul,hd',one_smul] at hi
  exact hi.symm.trans (actualOldPhysicalComplexConjIntegral432 volume _ hInt)

end
end Step17Source.Occupied.Marked
