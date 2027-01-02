import ActualOldOrdinaryOriginalBandTransportGroupedWeakCore432
import ActualOldOrdinaryOriginalGroupedEnd432
import ActualOldOrdinaryOriginalDirectMismatch432
import ActualOldOrdinaryOriginalStokesPhysicalBall432
/-! Original incoming P sign transport leaf, actual Vf field and
actual Vcolumn transport on the same lifted path. Relative stored
reads and true local Stokes filling are separate. Both retain the
same literal scalar Fourier/AP path coefficient. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativePathEdit948
open scoped Matrix BigOperators
set_option maxHeartbeats 1600000
attribute [local instance] Classical.propDecidable
variable {N:ℕ}[NeZero N]

theorem actualOldOrdinaryOriginalBandTransportGroupedWeak432{Read:Type}(steps:List ActualOrdinaryHistoryStep)
    (Vf Vcolumn:Config N)(cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a δ T:ℝ)
    (hδ:0≤δ)(hT:0≤T)(x y:ActualOldOrdinaryOriginalNativeSpin432 N)(p:ActualOldOrdinaryBandPath432)(c e:Fin 3)
    (x0:XuGap.ActualFiniteSU2OverlapU01.Site N)(hx:toNativeSite x0=x.1)
    (hRead:∀l∈actualOldOrdinaryOriginalReadList432 N x.1 (actualOldOrdinaryOriginalBandOrderedRoute432 p),
      actualOldNativeRelativeChord432 ((actualOldOrdinaryOriginalTupleField432 Vf) l) ((actualOldOrdinaryOriginalTupleField432 Vcolumn) l)≤δ)
    (hBall:∀v:XuGap.ActualFiniteSU2OverlapU01.Site N,nativeSupDist (toNativeSite x0) (toNativeSite v)≤3*actualOrdinaryEllCoverLength432 p.1+2→
      ∀i j:Fin 4,chord (plaquetteGroup Vcolumn v i j)≤T):
    let A:=actualOldOrdinaryOriginalBandTransportBank432 N steps (actualOldOrdinaryOriginalTupleField432 Vf) cut readF 1 a
    let Z:=actualOldOrdinaryOriginalBandTransportBank432 N steps (fun _=>1) cut readF 1 a
    let R:=actualOldOrdinaryOriginalGroupedEnd432 N A Z (fun _ _=>Equiv.refl _) Prod.fst
      (actualOldOrdinaryOriginalTupleField432 Vcolumn) readF a
    let D:ℝ:=actualOrdinaryEllCoverLength432 p.1
    ‖R.coeff x y p c e‖≤(‖actualOldOrdinaryHistorySignFourier432 steps p.1 x.2 y.2‖/24)*(2*δ*D+36*D^2*T):=by
  have hh:=actualOldOrdinaryOriginalBandTransportGroupedPathWeak432 steps Vf Vcolumn cut readF a δ T hδ hT x y p c e x0 hx hRead hBall
  dsimp only [] at hh
  unfold actualOldOrdinaryOriginalGroupedEnd432 actualOldOrdinaryOriginalBandTransportBank432
  dsimp only [Equiv.refl_apply]
  split_ifs with h
  · rw [actualOldOrdinaryOriginalFlatPathTransport432,adjoint_one,Matrix.smul_mul,Matrix.one_mul,←smul_sub]
    simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,norm_mul,norm_div,actualOldOrdinaryOriginalPathAPNorm432,mul_one,show ‖(24:ℂ)‖=24 by norm_num]
    simp only [Nat.cast_one,one_mul] 
    exact mul_le_mul_of_nonneg_left hh (div_nonneg (norm_nonneg _) (by norm_num))
  · simp;positivity
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandTransportGroupedWeak432
