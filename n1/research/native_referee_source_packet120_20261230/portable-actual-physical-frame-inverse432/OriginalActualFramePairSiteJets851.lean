import OriginalActualFramePairNativeHessian851
import Mathlib.Tactic

/-! Actual whole patch pair objective on physical sites, not
independent endpoints on the self pair. On x=y the genuine
stored empty path gives zero identically; distinct endpoints
use the verified actual four derivatives and true site shifts. -/
namespace XuGap.ActualFramePhysicalPair851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualFrameSqrtChart851
 ActualFrameHessianPrice851 ActualRowColQuadratic851 ActualFrameRowMinimizer851
open scoped BigOperators Matrix
noncomputable section
variable {I:Type}[DecidableEq I]

def siteShift (z:I→ZVec)(u:Slot I)(t:ℝ):I→ZVec:=
  fun x=>if x=u.1 then coordShift (z x) u.2 t else z x

def physicalSitePair (W:SU2)(z:I→ZVec)(x y:I):ℝ:=
  if x=y then 0 else physicalPair W (z x) (z y)

def physicalSiteGrad (W:SU2)(z:I→ZVec)(x y:I)(u:Slot I):ℝ:=
  if x=y then 0 else
    if u.1=x then pairGradLeft W (z x) (z y) u.2
    else if u.1=y then pairGradRight W (z x) (z y) u.2 else 0

def flatPairEntry (x y:I)(u v:Slot I):ℝ:=
  (if u.2=v.2 then 1 else 0)*
  ((if u.1=x then 1 else 0)-(if u.1=y then 1 else 0))*
  ((if v.1=x then 1 else 0)-(if v.1=y then 1 else 0))

def physicalSiteHessian (W:SU2)(z:I→ZVec)(x y:I)(u v:Slot I):ℝ:=
  flatPairEntry x y u v+physicalSinglePairErr W z x y u v

theorem actualSiteGrad (W:SU2)(z:I→ZVec)(x y:I)(u:Slot I)(hz:∀i,squareSum (z i)<1):
    HasDerivAt (fun t=>physicalSitePair W (siteShift z u t) x y) (physicalSiteGrad W z x y u) 0:=by
  by_cases hxy:x=y
  · simpa [physicalSitePair,physicalSiteGrad,hxy] using (hasDerivAt_const (0:ℝ) (0:ℝ))
  · by_cases hx:u.1=x
    · have hy:u.1≠y:=by intro hh;exact hxy (hx.symm.trans hh)
      simpa [physicalSitePair,physicalSiteGrad,siteShift,hxy,hx,hy,eq_comm] using
        actualPairGradL W (z x) (z y) u.2 (hz x)
    · by_cases hy:u.1=y
      · simpa [physicalSitePair,physicalSiteGrad,siteShift,hxy,hx,hy,eq_comm] using
          actualPairGradR W (z x) (z y) u.2 (hz y)
      · simpa [physicalSitePair,physicalSiteGrad,siteShift,hxy,hx,hy,Ne.symm hx,Ne.symm hy] using
          (hasDerivAt_const (0:ℝ) (physicalPair W (z x) (z y)))

theorem flatPairEntrySelf (x:I)(u v:Slot I):flatPairEntry x x u v=0:=by simp [flatPairEntry]

theorem actualSiteHessian (W:SU2)(z:I→ZVec)(x y:I)(u v:Slot I)(hz:∀i,squareSum (z i)<1):
    HasDerivAt (fun t=>physicalSiteGrad W (siteShift z v t) x y u) (physicalSiteHessian W z x y u v) 0:=by
  by_cases hxy:x=y
  · subst y
    simpa [physicalSiteGrad,physicalSiteHessian,physicalSinglePairErr,flatPairEntrySelf] using
      (hasDerivAt_const (0:ℝ) (0:ℝ))
  · by_cases hux:u.1=x
    · have huy:u.1≠y:=by intro hh;exact hxy (hux.symm.trans hh)
      by_cases hvx:v.1=x
      · have hvy:v.1≠y:=by intro hh;exact hxy (hvx.symm.trans hh)
        simpa [physicalSiteGrad,physicalSiteHessian,physicalSinglePairErr,flatPairEntry,siteShift,hxy,hux,huy,hvx,hvy,eq_comm,add_sub_cancel_left] using
          actualPairHessianLL W (z x) (z y) u.2 v.2 (hz x)
      · by_cases hvy:v.1=y
        · simpa [physicalSiteGrad,physicalSiteHessian,physicalSinglePairErr,flatPairEntry,siteShift,hxy,hux,huy,hvx,hvy,eq_comm] using
            actualPairHessianLR W (z x) (z y) u.2 v.2 (hz y)
        · simpa [physicalSiteGrad,physicalSiteHessian,physicalSinglePairErr,flatPairEntry,siteShift,hxy,hux,huy,hvx,hvy,Ne.symm hvx,Ne.symm hvy] using
            (hasDerivAt_const (0:ℝ) (pairGradLeft W (z x) (z y) u.2))
    · by_cases huy:u.1=y
      · by_cases hvx:v.1=x
        · have hvy:v.1≠y:=by intro hh;exact hxy (hvx.symm.trans hh)
          simpa [physicalSiteGrad,physicalSiteHessian,physicalSinglePairErr,flatPairEntry,siteShift,hxy,hux,huy,hvx,hvy,eq_comm] using
            actualPairHessianRL W (z x) (z y) u.2 v.2 (hz x)
        · by_cases hvy:v.1=y
          · simpa [physicalSiteGrad,physicalSiteHessian,physicalSinglePairErr,flatPairEntry,siteShift,hxy,hux,huy,hvx,hvy,eq_comm,add_sub_cancel_left] using
              actualPairHessianRR W (z x) (z y) u.2 v.2 (hz y)
          · simpa [physicalSiteGrad,physicalSiteHessian,physicalSinglePairErr,flatPairEntry,siteShift,hxy,Ne.symm hxy,hux,huy,hvx,hvy,Ne.symm hvx,Ne.symm hvy] using
              (hasDerivAt_const (0:ℝ) (pairGradRight W (z x) (z y) u.2))
      · simpa [physicalSiteGrad,physicalSiteHessian,physicalSinglePairErr,flatPairEntry,siteShift,hxy,hux,huy] using
          (hasDerivAt_const (0:ℝ) (0:ℝ))

variable {J:Type}[Fintype I][Fintype J]

omit [Fintype I] in theorem actualSitePairRead (W:I→I→J→SU2)(w:J→ℝ)(z:I→ZVec)
    (hz:∀i,squareSum (z i)<1)(hself:∀x o,W x x o=1)(x y:I):
    ∑o:J,w o*physicalSitePair (W x y o) z x y=
      pairCost W w (fun i=>nativeChartGroup (z i) (hz i)) x y/2:=by
  by_cases hxy:x=y
  · subst y
    rw [pairCostSelf W w hself]
    simp [physicalSitePair]
  · unfold physicalSitePair pairCost
    simp only [hxy,if_false,physicalPairExact _ _ _ (hz x) (hz y)]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl;intro o _
    ring

end
end XuGap.ActualFramePhysicalPair851
#print axioms XuGap.ActualFramePhysicalPair851.actualSiteGrad
#print axioms XuGap.ActualFramePhysicalPair851.actualSiteHessian
#print axioms XuGap.ActualFramePhysicalPair851.actualSitePairRead
