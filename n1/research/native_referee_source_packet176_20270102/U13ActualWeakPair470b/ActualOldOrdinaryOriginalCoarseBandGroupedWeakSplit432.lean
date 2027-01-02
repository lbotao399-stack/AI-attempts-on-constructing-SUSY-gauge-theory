import ActualOldOrdinaryOriginalCoarseBandGroupedWeakCore432
import ActualOldOrdinaryOriginalBandPathPrice432
import ActualOldOrdinaryOriginalGroupedEnd432
import ActualOldOrdinaryOriginalStokesPhysicalBall432
/-! Actual outgoing H transport leaf in shifted smooth compression chart.
The genuine coarse Ustar word and compatible Vcolumn fine word use
exact L positive/negative expansion per stored hop, then same-lift
local Stokes to the actual canonical fine lift. No second AP sign. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeAdjointPathLipschitz851 XuGap.ActualRepairCompatiblePair851
open scoped Matrix BigOperators
set_option maxHeartbeats 1600000
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}[NeZero N][NeZero M]

theorem actualOldOrdinaryOriginalCoarseBandGroupedWeak432{Read:Type}(L:ℕ)(hL:0<L)(hNM:N=L*M)
    (steps:List ActualOrdinaryHistoryStep)(Ustar:Config M)(V:Config N)(g:XuGap.ActualFiniteSU2OverlapU01.Site N→SU2)
    (d0:ℝ)(hd:0≤d0)(χ:ℝ→ℝ)(hχ:∀s,0≤χ s ∧ χ s≤1)
    (hRoots:∀v:XuGap.ActualFiniteSU2OverlapU01.Site M,g (fineCenter L hL hNM v)=1)
    (cut:Fin 4→ZMod M)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)
    (a T:ℝ)(hT:0≤T)(x y:ActualOldOrdinaryOriginalNativeSpin432 M)(p:ActualOldOrdinaryBandPath432)(c e:Fin 3)
    (x0:XuGap.ActualFiniteSU2OverlapU01.Site M)(hx:toNativeSite x0=x.1)
    (hBall:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,nativeSupDist (toNativeSite (fineCenter L hL hNM x0)) (toNativeSite v)≤3*L*actualOrdinaryEllCoverLength432 p.1+2→
      ∀i j:Fin 4,chord (plaquetteGroup (repairedFine L Ustar V g d0 χ) v i j)≤T):
    let A:=actualOldOrdinaryOriginalBandTransportBank432 M steps (actualOldOrdinaryOriginalTupleField432 Ustar) cut readC L a
    let Z:=actualOldOrdinaryOriginalBandTransportBank432 M steps (fun _=>1) cut readC L a
    let W:=actualOldOrdinaryOriginalShiftField432 N (fun _=>(((L-1)/2:ℕ):ZMod N))
      (actualOldOrdinaryOriginalTupleField432 (repairedFine L Ustar V g d0 χ))
    let R:=actualOldOrdinaryOriginalGroupedEnd432 N A Z (fun _ _=>Equiv.refl _) (fun x=>actualOldOrdinaryOriginalSmoothRoot432 N M L x.1) W readF a
    let D:ℝ:=actualOrdinaryEllCoverLength432 p.1
    ‖R.coeff x y p c e‖≤(‖actualOldOrdinaryHistorySignFourier432 steps p.1 x.2 y.2‖/24)*
      (4*(L:ℝ)*d0*D+36*((L:ℝ)*D)^2*T):=by
  have hG:=actualOldOrdinaryOriginalCoarseBandGroupedPathWeak432 L hL hNM steps Ustar V g d0 hd χ hχ hRoots cut readC readF a T hT x y p c e x0 hx hBall
  dsimp only [] at hG
  unfold actualOldOrdinaryOriginalGroupedEnd432 actualOldOrdinaryOriginalBandTransportBank432
  dsimp only [Equiv.refl_apply]
  split_ifs with h
  · rw [actualOldOrdinaryOriginalFlatPathTransport432,adjoint_one,Matrix.smul_mul,Matrix.one_mul,←smul_sub]
    simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,norm_mul,norm_div,actualOldOrdinaryOriginalPathAPNorm432,mul_one,show ‖(24:ℂ)‖=24 by norm_num]
    exact mul_le_mul_of_nonneg_left hG (div_nonneg (norm_nonneg _) (by norm_num))
  · simp;positivity
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCoarseBandGroupedWeak432
