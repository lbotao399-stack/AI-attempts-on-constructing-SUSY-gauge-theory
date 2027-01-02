import ActualOldNativeBareFixedRadiusFieldJet432
import ActualOldNativeBareCappedFullLineJet432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix Matrix.Norms.L2Operator ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n:ℕ}[NeZero n]{Read:Type}
local notation "E" => (Link n×Fin 3→ℝ)
local notation "Uexp" => (fun (v:E) (e:Link n)=>actualFrameExpGroup (fun c=>v (e,c)))
-- All three shape rosters are the true original physical blocks with literal radius and stride.
def actualOldNativeBareDirectHShape432(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):=
  actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutH432 cut (Uexp 0)) 1 rm 1 a
def actualOldNativeBareDirectTShape432(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):=
  actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutSlack432 cut (Uexp 0)) 2 rm 1 a
def actualOldNativeBareDirectDShape432(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):=
  let k:=actualOldNativeBareBlockLength432
  actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutCappedPower432 cut (Uexp 0) k) (2*k) rm 1 a
def actualOldNativeBareDirectHField432(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    ActualNativePathField432 (actualOldNativeBareDirectHShape432 cut rm a) E:=
  fun i j _ v c d=>actualOldNativeBareCutH432 cut (Uexp v) (i.1,i.2,c) (j.1,j.2,d)
def actualOldNativeBareDirectTField432(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    ActualNativePathField432 (actualOldNativeBareDirectTShape432 cut rm a) E:=
  fun i j _ v c d=>actualOldNativeBareCutSlack432 cut (Uexp v) (i.1,i.2,c) (j.1,j.2,d)
def actualOldNativeBareDirectDField432(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ):
    ActualNativePathField432 (actualOldNativeBareDirectDShape432 cut rm a) E:=
  fun i j _ v c d=>actualOldNativeBareCutCappedPower432 cut (Uexp v) actualOldNativeBareBlockLength432 (i.1,i.2,c) (j.1,j.2,d)
structure ActualOldNativeBareDirectHTDData432(cut:NativeSite n)(rm:Link n→List Read)(a R:ℝ)
    (h0 h1 h2 t0 t1 t2 d1 d2:ℝ≥0∞) where
  H:ActualNativeCommonPathJetEnvelope432 (actualOldNativeBareDirectHShape432 cut rm a)
  T:ActualNativeCommonPathJetEnvelope432 (actualOldNativeBareDirectTShape432 cut rm a)
  D:ActualNativeCommonPathJetEnvelope432 (actualOldNativeBareDirectDShape432 cut rm a)
  Hfield:ActualNativeCommonFieldJetBound432 _ (actualOldNativeBareDirectHField432 cut rm a) H {v|‖v‖<R}
  Tfield:ActualNativeCommonFieldJetBound432 _ (actualOldNativeBareDirectTField432 cut rm a) T {v|‖v‖<R}
  Dfield:ActualNativeCommonFieldJetBound432 _ (actualOldNativeBareDirectDField432 cut rm a) D {v|‖v‖<R}
  H0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 _ H.e0) h0
  H1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 _ H.e1) h1
  H2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 _ H.e2) h2
  T0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 _ T.e0) t0
  T1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 _ T.e1) t1
  T2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 _ T.e2) t2
  D0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 _ D.e0) (1/4)
  D1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 _ D.e1) d1
  D2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 _ D.e2) d2


end
end Step17Source.Occupied.Marked
