import B7ActualOldNativeEllNumericalReadAgreement432
import ActualCorrectedOutputSclUnmaskedJan02

/-! True original relaxed ell selector on the complete raw relevant
face list. Good physical coarse Bad tests force this actual selector;
the analytic identity fill does not evaluate it again. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualNativeSelectorCut851
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualCorrectedEllKeepFromAllGoodJan02(V:Config n)(tc rsel:ℝ)
    (ht:0≤tc)(hr:0<rsel)(p:RegisteredFace n)
    (hd:∀q:RegisteredFace n,0≤registeredFaceDistance p q)
    (hgood:∀q∈actualOldRelevantSelectorFaces432 tc rsel registeredFaceDistance p,
      chord (plaquetteGroup V q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))≤tc):
    actualOldNativeEllKeep432 V tc rsel p=true:=by
  unfold actualOldNativeEllKeep432
  apply (actualOldRetainedRelevant_iff432 tc rsel registeredFaceDistance
    (fun q:RegisteredFace n=>chord (plaquetteGroup V q.1
      (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1)))
    (fun _=>actualCompactChordBound _) p).mpr
  intro q hq
  have he:1≤Real.exp (registeredFaceDistance p q/rsel):=by
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (div_nonneg (hd q) hr.le)
  exact (hgood q hq).trans (by simpa using mul_le_mul_of_nonneg_left he ht)

end
end Step17Source.Occupied.Marked
