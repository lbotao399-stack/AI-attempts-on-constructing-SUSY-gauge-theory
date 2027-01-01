import ActualOldRegisteredOrdinaryInputCoreUnified432
import OriginalActualNativeSelectorCut851
/-! The actual old relaxed coarse retained test is true from the
complete bounded-radius physical good face ball. Outside, use
compact chord≤2 and the exact exponential threshold; no need to
check every distant raw face or differentiate the global Boolean. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualNativeSelectorCut851 XuGap.ActualU1GaugeAdmissionU01
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualOldNativeGoodCarryRetainedBall432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (U Ubar:Config n)(W:Config m)(Q:RegisteredBond m→SU2)(R:ℕ)
    (q:RegisteredFace m)(Rg:ℝ)(ht:0<v.tc)(hr:0<v.rsel)
    (hdelay:v.rsel*Real.log (2/v.tc)≤Rg)
    (hball:∀p:RegisteredFace m,registeredFaceDistance q p≤Rg→
      chord (plaquetteGroup W p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))≤v.tc):
    (registeredOrdinaryInput S step row v U Ubar W Q R).eval.maskc q=true:=by
  change retained v.tc v.rsel registeredFaceDistance
    (fun p=>chord (plaquetteGroup W p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))) q=true
  rw [retained_iff]
  intro p
  by_cases hp:registeredFaceDistance q p≤Rg
  · refine (hball p hp).trans ?_
    have h0:0≤registeredFaceDistance q p:=by unfold registeredFaceDistance;positivity
    exact le_mul_of_one_le_right ht.le (Real.one_le_exp (div_nonneg h0 hr.le))
  · have hlog:Real.log (2/v.tc)≤registeredFaceDistance q p/v.rsel:=
      (le_div_iff₀ hr).mpr (by nlinarith [lt_of_not_ge hp])
    have he:2/v.tc≤Real.exp (registeredFaceDistance q p/v.rsel):=by
      rw [←Real.exp_log (div_pos (by norm_num) ht)]
      exact Real.exp_le_exp.mpr hlog
    have h2:2≤v.tc*Real.exp (registeredFaceDistance q p/v.rsel):=by
      have hh:2≤Real.exp (registeredFaceDistance q p/v.rsel)*v.tc:=(div_le_iff₀ ht).mp he
      linarith
    exact (actualCompactChordBound _).trans h2

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGoodCarryRetainedBall432
