import XuGap.ActualNativeOccupiedEnergy
import XuGap.ActualNativeHalfOverlapEnergy
import XuGap.ActualNativePositiveBand
import XuGap.ActualNativePositiveBandBound
import XuGap.ActualNativeStationaryGraph
import XuGap.ActualNativeStationaryRate
namespace XuGap.ActualNativeOccupiedGraphEnergy
noncomputable section
set_option maxHeartbeats 1000000
open scoped BigOperators Matrix
open XuGap.ActualNativeHalfOverlapComparator XuGap.ActualNativeHalfOverlapEnergy
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignDefect XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativePositiveBand XuGap.ActualNativePositiveBandBound XuGap.ActualNativeSpectralProjection
open XuGap.ActualNativeStationaryGraph XuGap.ActualNativeStationaryRate XuGap.ActualNativeStationaryRows
open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure XuGap.ActualMagneticGraphProjector
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeBandSignHaar XuGap.ActualNativeHaarWeights XuGap.ActualMagneticSignedPaths
open XuGap.ActualNativeSignSchur XuGap.ActualNativeOccupiedComparison XuGap.ActualNativeOccupiedEnergy

/-- Exact comparison between the same stationary occupied graph
and native transported free D, on the original physical site/color/spin
matrix. The supplied G is the evaluated actual Stationary register. -/
theorem occupied_graph_energy (n:ℕ) [NeZero n] (k:ℕ)
    (U:Site n → Step → ColorMat) (δ:ℝ) (hδ:0≤δ)
    (hU:∀ x a,‖(colorLift (U x a):COp)‖≤1)
    (hstar:∀ x a,star (colorLift (U x a):COp)=colorLift (U (torusShift n x (stepVector a)) (opposite a)))
    (hconcat:∀ (x:Site n) (r s:HIndex),
      ‖physicalOrderTransport n U x r*physicalOrderTransport n U (torusShift n x r) s-
        physicalOrderTransport n U x (r+s)‖≤(2*δ)*(indexLength r+indexLength s)^2)
    (hq:96*δ*nativeMoment 2*nativeMoment 0<1)
    (c:ℝ) (hc:0≤c) (hcR:c≤nativeRate)
    (G:Matrix (FullIndex n) (FullIndex n) ℂ) (g:ℝ) (hg:0≤g)
    (hGr:rowBound (stationaryWeight n c) G g)
    (hGc:colBound (stationaryWeight n c) G g)
    (hb:(1+(1+12*nativeMoment 0*(1+(96*δ*nativeMoment 2*nativeMoment 0)/(1-96*δ*nativeMoment 2*nativeMoment 0)))/2)*g*
      ((1+12*nativeMoment 0*(1+(96*δ*nativeMoment 2*nativeMoment 0)/(1-96*δ*nativeMoment 2*nativeMoment 0)))/2)<1)
    (v:FullIndex n → ℂ):
    let S:=actualSignMatrix n k U
    let hS:=actualSignMatrix_hermitian n k U hU hstar
    let H:=positiveProjection S hS
    let F:=graphF H (graphC H G)
    let q:=96*δ*nativeMoment 2*nativeMoment 0
    let a:=(1+12*nativeMoment 0*(1+q/(1-q)))/2
    let b:=(1+a)*g*a
    let d:=2*b+b*b+(a+b)*(b*b/(1-b*b))*(a+b)
    let e:=6*nativeMoment 0*(q/(1-q))
    Fᴴ=F ∧ F*F=F ∧
      ∑ i,‖(occupiedHalfOverlap n F-bandMatrix n k U).mulVec v i‖^2≤(d+e)^2*∑ i,‖v i‖^2:=by
  let S:=actualSignMatrix n k U
  let hS:=actualSignMatrix_hermitian n k U hU hstar
  let H:=positiveProjection S hS
  let F:=graphF H (graphC H G)
  let q:=96*δ*nativeMoment 2*nativeMoment 0
  let a:=(1+12*nativeMoment 0*(1+q/(1-q)))/2
  let b:=(1+a)*g*a
  let d:=2*b+b*b+(a+b)*(b*b/(1-b*b))*(a+b)
  let e:=6*nativeMoment 0*(q/(1-q))
  have hq0:0≤q:=by dsimp [q];have h0:=nativeMoment_nonneg 0;have h2:=nativeMoment_nonneg 2;positivity
  have hq1:0<1-q:=sub_pos.mpr hq
  have ha:0≤a:=by dsimp [a];have h0:=nativeMoment_nonneg 0;positivity
  have hb0:0≤b:=by dsimp [b];positivity
  have hb1:b<1:=hb
  have hd:0≤d:=by
    dsimp [d]
    have hb2:0<1-b*b:=by nlinarith
    positivity
  have he:0≤e:=by dsimp [e];have h0:=nativeMoment_nonneg 0;positivity
  have hh:=actualSignMatrix_defect_row n k U δ hδ hU hconcat
  have hH:=positiveProjection_star S hS
  have hI:=positiveProjection_idem S hS q hq hh
  have hBand:=positiveBand_rowCol n k U δ hδ hU hstar hconcat hq
  have hHr:rowBound (stationaryWeight n c) H a:=rowBound_lower_rate n c hcR H a hBand.1
  have hHc:colBound (stationaryWeight n c) H a:=colBound_lower_rate n c hcR H a hBand.2.1
  have hcHr:rowBound (stationaryWeight n c) (1-H) (1+a):=rowBound_lower_rate n c hcR _ _ hBand.2.2.1
  have hcHc:colBound (stationaryWeight n c) (1-H) (1+a):=colBound_lower_rate n c hcR _ _ hBand.2.2.2
  have hG:=native_stationary_graph n c hc H G hI hH a g ha hg hb hHr hHc hcHr hcHc hGr hGc
  have hE:=halfOverlap_weighted_error n k U δ hδ hU hstar hconcat hq
  have hEr:rowBound (stationaryWeight n c) (occupiedHalfOverlap n H-bandMatrix n k U) e:=by
    rw [occupiedHalfOverlap_positive]
    exact rowBound_lower_rate n c hcR _ _ hE.1
  have hEc:colBound (stationaryWeight n c) (occupiedHalfOverlap n H-bandMatrix n k U) e:=by
    rw [occupiedHalfOverlap_positive]
    exact colBound_lower_rate n c hcR _ _ hE.2
  exact ⟨hG.1,hG.2.1,occupied_comparison_energy n c hc F H (bandMatrix n k U) d e hd he hG.2.2.2.1 hG.2.2.2.2 hEr hEc v⟩

end
end XuGap.ActualNativeOccupiedGraphEnergy
#print axioms XuGap.ActualNativeOccupiedGraphEnergy.occupied_graph_energy
