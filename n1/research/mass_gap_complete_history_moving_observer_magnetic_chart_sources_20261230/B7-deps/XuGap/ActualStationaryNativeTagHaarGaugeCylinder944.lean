import XuGap.ActualStationaryRawHaarGaugeChart944
import XuGap.ActualStationaryNativeCommonTagHaarCylinder944

/-! Two true original finite-period raw tag/Haar cylinders agree
under a local actual physical tag match and endpoint gauge frames.
Frames may depend on the complete retained earlier tag assignments,
not on the retained Haar integration variables. Each omitted
exterior is integrated in its own normalized original law. -/
namespace XuGap.ActualStationaryNativeTagHaarGaugeCylinder944
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link)
open XuGap.ActualStationaryNativeCommonTagCylinder944
open XuGap.ActualStationaryNativeTagHaarCylinder944
open XuGap.ActualStationaryNativeCommonTagHaarCylinder944
open XuGap.ActualStationaryRawHaarGaugeChart944
noncomputable section
variable {n m n' m':ℕ} {A B T T':Type} [Fintype A] [Fintype B] [Fintype T] [Fintype T']
variable {p:Site m→Prop} {r:Link m→Prop} {p':Site m'→Prop} {r':Link m'→Prop}
    [DecidablePred p] [DecidablePred r] [DecidablePred p'] [DecidablePred r']
variable {I:Type} [Fintype I] {J J':Type*} [Fintype J] [Fintype J'] {y:ℝ}

theorem nativeCommonTagHaarGaugeCylinder (hy:0≤y)
    (D:NativeTagHaarData (n:=n) (A:=A) (B:=B) (T:=T) p r I J y)
    (D':NativeTagHaarData (n:=n') (A:=A) (B:=B) (T:=T') p' r' I J' y)
    (es:{k:Site m//p k}≃{k:Site m'//p' k}) (eb:{e:Link m//r e}≃{e:Link m'//r' e})
    (g h:({k:Site m//p k}→A)→({e:Link m//r e}→B)→I→SU2)
    (hs:∀ k a,D.X.localSite k a=D'.X.localSite (es k) a)
    (hb:∀ i e j,D.X.localBond i e j=D'.X.localBond (fun k=>i (es.symm k)) (eb e) j)
    (hq:∀ i j,D'.localQ (fun k=>i (es.symm k)) (fun e=>j (eb.symm e))=
      gaugeEquiv (g i j) (h i j) (D.localQ i j))
    (hf:∀ i j v,D.f i j v=D'.f (fun k=>i (es.symm k)) (fun e=>j (eb.symm e))
      (gaugeEquiv (g i j) (h i j) v)):
    D.fullRead=D'.fullRead:=by
  rw [D.full_eq hy,D'.full_eq hy]
  apply nativeCommonTagCylinder D.localCylinder D'.localCylinder es eb hs hb
  intro i j
  change haarTagLocalRead y D.localQ D.f i j=
    haarTagLocalRead y D'.localQ D'.f (fun k=>i (es.symm k)) (fun e=>j (eb.symm e))
  unfold haarTagLocalRead
  rw [hq i j]
  exact rawGaugeRead y (g i j) (h i j) (D.localQ i j) (D.f i j) _ (hf i j)

end
end XuGap.ActualStationaryNativeTagHaarGaugeCylinder944
#print axioms XuGap.ActualStationaryNativeTagHaarGaugeCylinder944.nativeCommonTagHaarGaugeCylinder
