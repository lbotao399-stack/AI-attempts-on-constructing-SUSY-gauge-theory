import XuGap.ActualStationaryNativeRawStepObserver944
import XuGap.ActualStationaryRawPairedHistory944

/-! Actual variable-roster history stage constructor. Its left/right
conditional reads are the literal original RawStep.read on each
held input; related local chart uses the whole true retained
site/bond/physical Haar read with same temperature. -/
namespace XuGap.ActualStationaryNativeRawPairedStep944
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link)
open XuGap.ActualStationaryNativeRawStepObserver944
open XuGap.ActualStationaryNativeCommonTagHaarCylinder944
open XuGap.ActualStationaryNativeCommonTagCylinder944
open XuGap.ActualStationaryRawHaarGaugeChart944
open XuGap.ActualStationaryRawPairedHistory944
noncomputable section
variable {n m n' m':ℕ} {A B T T':Type} [Fintype A] [Fintype B] [Fintype T] [Fintype T']
variable {p:Site m→Prop} {r:Link m→Prop} {p':Site m'→Prop} {r':Link m'→Prop}
    [DecidablePred p] [DecidablePred r] [DecidablePred p'] [DecidablePred r']
variable {I:Type} [Fintype I] {J J':Type*} [Fintype J] [Fintype J'] {y:ℝ}
variable {S O S' O':Type*}

structure NativeStepMatch
    (D:RawStep (n:=n) (A:=A) (B:=B) (T:=T) S O p r I J y)
    (D':RawStep (n:=n') (A:=A) (B:=B) (T:=T') S' O' p' r' I J' y)
    (x:S) (x':S') (R:O→O'→Prop) where
  es:{k:Site m//p k}≃{k:Site m'//p' k}
  eb:{e:Link m//r e}≃{e:Link m'//r' e}
  g:({k:Site m//p k}→A)→({e:Link m//r e}→B)→I→SU2
  h:({k:Site m//p k}→A)→({e:Link m//r e}→B)→I→SU2
  hs:∀ k a,(D.base x).X.localSite k a=(D'.base x').X.localSite (es k) a
  hb:∀ i e j,(D.base x).X.localBond i e j=
    (D'.base x').X.localBond (fun k=>i (es.symm k)) (eb e) j
  hq:∀ i j,(D'.base x').localQ (fun k=>i (es.symm k)) (fun e=>j (eb.symm e))=
    gaugeEquiv (g i j) (h i j) ((D.base x).localQ i j)
  hout:∀ i j v,R (D.out x i j v)
    (D'.out x' (fun k=>i (es.symm k)) (fun e=>j (eb.symm e)) (gaugeEquiv (g i j) (h i j) v))

def nativePairedStep (hy:0≤y)
    (D:RawStep (n:=n) (A:=A) (B:=B) (T:=T) S O p r I J y)
    (D':RawStep (n:=n') (A:=A) (B:=B) (T:=T') S' O' p' r' I J' y)
    (Rin:S→S'→Prop) (Rout:O→O'→Prop)
    (M:∀ x x',Rin x x'→NativeStepMatch D D' x x' Rout):
    StepPair S S' O O' Rin Rout where
  left:=D.read
  right:=D'.read
  leftAdm:=D.Adm
  rightAdm:=D'.Adm
  related:=by
    intro F F' hF hF' hread x x' hR
    let W:=M x x' hR
    exact nativeRawStep_related hy D D' x x' Rout F F' hF hF' hread
      W.es W.eb W.g W.h W.hs W.hb W.hq W.hout

@[simp] theorem nativePairedStep_left (hy:0≤y)
    (D:RawStep (n:=n) (A:=A) (B:=B) (T:=T) S O p r I J y)
    (D':RawStep (n:=n') (A:=A) (B:=B) (T:=T') S' O' p' r' I J' y)
    (Rin:S→S'→Prop) (Rout:O→O'→Prop)
    (M:∀ x x',Rin x x'→NativeStepMatch D D' x x' Rout):
    (nativePairedStep hy D D' Rin Rout M).left=D.read:=rfl

@[simp] theorem nativePairedStep_right (hy:0≤y)
    (D:RawStep (n:=n) (A:=A) (B:=B) (T:=T) S O p r I J y)
    (D':RawStep (n:=n') (A:=A) (B:=B) (T:=T') S' O' p' r' I J' y)
    (Rin:S→S'→Prop) (Rout:O→O'→Prop)
    (M:∀ x x',Rin x x'→NativeStepMatch D D' x x' Rout):
    (nativePairedStep hy D D' Rin Rout M).right=D'.read:=rfl

end
end XuGap.ActualStationaryNativeRawPairedStep944
#print axioms XuGap.ActualStationaryNativeRawPairedStep944.nativePairedStep
#print axioms XuGap.ActualStationaryNativeRawPairedStep944.nativePairedStep_left
#print axioms XuGap.ActualStationaryNativeRawPairedStep944.nativePairedStep_right
