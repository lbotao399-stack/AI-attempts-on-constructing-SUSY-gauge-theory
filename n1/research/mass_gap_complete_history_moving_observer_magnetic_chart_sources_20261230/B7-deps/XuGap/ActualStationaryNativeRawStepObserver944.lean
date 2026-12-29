import XuGap.ActualStationaryNativeTagHaarGaugeCylinder944
import XuGap.ActualStationaryRawHistoryAdmitted944

/-! Actual original conditional raw step on retained physical output
state: the same whole site/bond/tree tag, predictor Q, physical
Haar, and omitted roster are kept when changing the admitted
observer. The local output is the true retained read, not a new
probability law chosen for each observer. -/
namespace XuGap.ActualStationaryNativeRawStepObserver944
open MeasureTheory
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link gaugeHaar)
open XuGap.ActualStationaryNativeCommonTagHaarCylinder944
open XuGap.ActualStationaryNativeTagHaarGaugeCylinder944
open XuGap.ActualStationaryNativeCommonTagCylinder944
open XuGap.ActualStationaryRawHaarGaugeChart944
noncomputable section
variable {n m:ℕ} {A B T:Type} [Fintype A] [Fintype B] [Fintype T]
variable {p:Site m→Prop} {r:Link m→Prop} [DecidablePred p] [DecidablePred r]
variable {I:Type} [Fintype I] {J:Type*} [Fintype J] {y:ℝ}
variable {S O:Type*}

structure RawStep (S O:Type*) (p:Site m→Prop) (r:Link m→Prop)
    [DecidablePred p] [DecidablePred r] (I:Type) [Fintype I] (J:Type*) [Fintype J] (y:ℝ) where
  base:S→NativeTagHaarData (n:=n) (A:=A) (B:=B) (T:=T) p r I J y
  out:S→({k:Site m//p k}→A)→({e:Link m//r e}→B)→(I→SU2)→O
  Adm:(O→ℂ)→Prop
  integral : ∀ (x:S) (F:O→ℂ),Adm F→∀ R,
    Integrable (fun V:I⊕J→SU2=>F (out x (fun k=>R.1 k) (fun e=>R.2.1 e) (V ∘ Sum.inl))*
      (originalRawRosterDensity944 y ((base x).Q R) V:ℂ)) (Measure.pi fun _ :I⊕J=>gaugeHaar)

def RawStep.read (D:RawStep (n:=n) (A:=A) (B:=B) (T:=T) S O p r I J y)
    (F:O→ℂ) (x:S):ℂ:=
  ∑ R:OriginalWholeTag944 m A B T,
    (∫ V:I⊕J→SU2,F (D.out x (fun k=>R.1 k) (fun e=>R.2.1 e) (V ∘ Sum.inl))*
      (originalRawRosterDensity944 y ((D.base x).Q R) V:ℂ) ∂(Measure.pi fun _ :I⊕J=>gaugeHaar))*
      (originalWholeWeight944 (D.base x).X.s (D.base x).X.b (D.base x).X.t (D.base x).X.U R:ℂ)

def RawStep.data (D:RawStep (n:=n) (A:=A) (B:=B) (T:=T) S O p r I J y)
    (F:O→ℂ) (hF:D.Adm F) (x:S):NativeTagHaarData (n:=n) (A:=A) (B:=B) (T:=T) p r I J y:=
  {(D.base x) with f:=fun i j V=>F (D.out x i j V), hi:=D.integral x F hF}

theorem RawStep.read_data (D:RawStep (n:=n) (A:=A) (B:=B) (T:=T) S O p r I J y)
    (F:O→ℂ) (hF:D.Adm F) (x:S):D.read F x=(D.data F hF x).fullRead:=rfl

variable {n' m':ℕ} {T':Type} [Fintype T'] {J':Type*} [Fintype J']
    {p':Site m'→Prop} {r':Link m'→Prop} [DecidablePred p'] [DecidablePred r']
    {S' O':Type*}

theorem nativeRawStep_related (hy:0≤y)
    (D:RawStep (n:=n) (A:=A) (B:=B) (T:=T) S O p r I J y)
    (D':RawStep (n:=n') (A:=A) (B:=B) (T:=T') S' O' p' r' I J' y)
    (x:S) (x':S') (R:O→O'→Prop) (F:O→ℂ) (F':O'→ℂ)
    (hF:D.Adm F) (hF':D'.Adm F') (hread:∀ u v,R u v→F u=F' v)
    (es:{k:Site m//p k}≃{k:Site m'//p' k}) (eb:{e:Link m//r e}≃{e:Link m'//r' e})
    (g h:({k:Site m//p k}→A)→({e:Link m//r e}→B)→I→SU2)
    (hs:∀ k a,(D.base x).X.localSite k a=(D'.base x').X.localSite (es k) a)
    (hb:∀ i e j,(D.base x).X.localBond i e j=
      (D'.base x').X.localBond (fun k=>i (es.symm k)) (eb e) j)
    (hq:∀ i j,(D'.base x').localQ (fun k=>i (es.symm k)) (fun e=>j (eb.symm e))=
      gaugeEquiv (g i j) (h i j) ((D.base x).localQ i j))
    (hout:∀ i j v,R (D.out x i j v)
      (D'.out x' (fun k=>i (es.symm k)) (fun e=>j (eb.symm e)) (gaugeEquiv (g i j) (h i j) v))):
    D.read F x=D'.read F' x':=by
  rw [D.read_data F hF x,D'.read_data F' hF' x']
  exact nativeCommonTagHaarGaugeCylinder hy (D.data F hF x) (D'.data F' hF' x') es eb g h
    hs hb hq (fun i j v=>hread _ _ (hout i j v))

end
end XuGap.ActualStationaryNativeRawStepObserver944
#print axioms XuGap.ActualStationaryNativeRawStepObserver944.RawStep.read_data
#print axioms XuGap.ActualStationaryNativeRawStepObserver944.nativeRawStep_related
