import ActualOldNativeFirstAlignedResolventShape432
import ActualOldNativeCompressionProductGaugeShape432
import ActualOldNativeSmoothGaugeShape432
import ActualOldNativeBandProjectionGaugeShape432
import ActualOldNativeCorrectorGaugeShape432
import ActualOldNativeBareProjectionGaugeShape432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairedGaugeFrame851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2300000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
def actualOldNativeJointGaugeHeldPair432(p:ActualOldNativeHeldPair432 n m)(f:Site n→SU2)(g:Site m→SU2):ActualOldNativeHeldPair432 n m:=
  ⟨gaugeFrame f p.Vstar,gaugeFrame g p.Ustar,gaugeFrame f p.Vf,gaugeFrame f p.Vcolumn⟩

theorem actualOldNativeFirstRawProductGaugeShape432(L:ℕ)(hL:0<L)(hn:n=L*m)(p:ActualOldNativeHeldPair432 n m)
    (f:Site n→SU2)(g:Site m→SU2)(hfg:∀y,f (fineCenter L hL hn y)=g y)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(readX readF:Link n→List Read)(readC:Link m→List Read)(z ζ:ℂ):
    ActualOldNativeGaugeShape432
      (actualOldNativeFirstRawProductShape432 L hL hn (actualOldNativeJointGaugeHeldPair432 p f g) p cutF cutC η K a readX readF readC z z ζ ζ)
      (fun i=>f (actualOldNativeCompressionFineSite432 L hL hn i)) (fun j=>f (actualOldNativeCompressionFineSite432 L hL hn j)):=by
  let f':ActualOldNativeSpinSite432 n→SU2:=fun i=>f i.1
  let g':ActualOldNativeSpinSite432 m→SU2:=fun j=>g j.1
  let F:=actualOldNativeOccupiedSpinFourier432 L hL .smooth
  have hf:actualOldNativeMixedGaugeFrame432 f' g'=fun i=>f (actualOldNativeCompressionFineSite432 L hL hn i):=by
    funext i;cases i with
    | inl _=>rfl
    | inr i=>exact (hfg i.val.1).symm
  have hs:=actualOldNativeSmoothGaugeShape432 L hL hn p.Vcolumn f g hfg cutF readX a
  have hp:=actualOldNativeBareProjectionGaugeShape432 cutF p.Vf f readF 1 a
  have hb:=ActualOldNativeGaugeShape432.one (Read:=Read) f'
  have hh:=actualOldNativeBandProjectionGaugeShape432 F p.Ustar g cutC η K readC L a
  have ha:=actualOldNativeCorrectorGaugeShape432 1 L (by decide) hL hn p.Vcolumn f ζ cutF readX a
  rw [←hf] at ha ⊢
  exact actualOldNativeCompressionProductGaugeShape432 hs hp hb hh ha z ζ
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstRawProductGaugeShape432
