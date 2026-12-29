import XuGap.ActualStationaryNativeTagHaarCylinder944

/-! Common actual raw held native tag/Haar cylinder at two physical
periods with one deterministic temperature. Both full raw readouts
use their original full gauge predictor and whole physical tag law;
only actual retained local factor and read matching is assumed.
Different omitted Haar and tag rosters are integrated in their own
conditional law. No signed interacting comparison or gauge equivalence. -/
noncomputable section
namespace XuGap.ActualStationaryNativeCommonTagHaarCylinder944
open MeasureTheory
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar Site Link Config)
open XuGap.ActualStationaryNativeCommonTagCylinder944
open XuGap.ActualStationaryNativeTagHaarCylinder944
variable {n m:ℕ} {A B T:Type} [Fintype A] [Fintype B] [Fintype T]
variable (p:Site m→Prop) (r:Link m→Prop) [DecidablePred p] [DecidablePred r]
variable (I J:Type*) [Fintype I] [Fintype J]

structure NativeTagHaarData (y:ℝ) where
  X : NativeTagCylinder (n:=n) (A:=A) (B:=B) (T:=T) p r
  Q : OriginalWholeTag944 m A B T→I⊕J→SU2
  a₀ : A
  b₀ : B
  t₀ : T
  hdep : ∀ R R':OriginalWholeTag944 m A B T,
    (∀ k,p k→R.1 k=R'.1 k)→(∀ e,r e→R.2.1 e=R'.2.1 e)→
      Q R ∘ Sum.inl=Q R' ∘ Sum.inl
  f : ({k:Site m//p k}→A)→({e:Link m//r e}→B)→(I→SU2)→ℂ
  hi : ∀ R,Integrable (fun V:I⊕J→SU2=>f (fun k=>R.1 k) (fun e=>R.2.1 e) (V ∘ Sum.inl)*
        (originalRawRosterDensity944 y (Q R) V:ℂ)) (Measure.pi fun _ :I⊕J=>gaugeHaar)

variable {p r I J} {y:ℝ}

def NativeTagHaarData.fullRead (D:NativeTagHaarData (n:=n) (A:=A) (B:=B) (T:=T) p r I J y):ℂ:=
  ∑ R:OriginalWholeTag944 m A B T,
    (∫ V:I⊕J→SU2,D.f (fun k=>R.1 k) (fun e=>R.2.1 e) (V ∘ Sum.inl)*
      (originalRawRosterDensity944 y (D.Q R) V:ℂ) ∂(Measure.pi fun _ :I⊕J=>gaugeHaar))*
      (originalWholeWeight944 D.X.s D.X.b D.X.t D.X.U R:ℂ)

def NativeTagHaarData.localQ (D:NativeTagHaarData (n:=n) (A:=A) (B:=B) (T:=T) p r I J y):
    ({k:Site m//p k}→A)→({e:Link m//r e}→B)→I→SU2:=
  localQCompletion D.Q D.a₀ D.b₀ D.t₀

def NativeTagHaarData.localCylinder (D:NativeTagHaarData (n:=n) (A:=A) (B:=B) (T:=T) p r I J y):
    NativeTagCylinder (n:=n) (A:=A) (B:=B) (T:=T) p r:=
  {D.X with f:=haarTagLocalRead y D.localQ D.f}

theorem NativeTagHaarData.full_eq (D:NativeTagHaarData (n:=n) (A:=A) (B:=B) (T:=T) p r I J y)
    (hy:0≤y): D.fullRead=D.localCylinder.full:=
  nativeTagHaarCylinder_read D.X y hy D.Q D.a₀ D.b₀ D.t₀ D.hdep D.f D.hi

variable {n' m':ℕ} {T':Type} [Fintype T'] {J':Type*} [Fintype J']
    {p':Site m'→Prop} {r':Link m'→Prop} [DecidablePred p'] [DecidablePred r']

theorem nativeCommonTagHaarCylinder (hy:0≤y)
    (D:NativeTagHaarData (n:=n) (A:=A) (B:=B) (T:=T) p r I J y)
    (D':NativeTagHaarData (n:=n') (A:=A) (B:=B) (T:=T') p' r' I J' y)
    (es:{k:Site m//p k}≃{k:Site m'//p' k})
    (eb:{e:Link m//r e}≃{e:Link m'//r' e})
    (hs:∀ k a,D.X.localSite k a=D'.X.localSite (es k) a)
    (hb:∀ i e j,D.X.localBond i e j=D'.X.localBond (fun k=>i (es.symm k)) (eb e) j)
    (hq:∀ i j,D.localQ i j=D'.localQ (fun k=>i (es.symm k)) (fun e=>j (eb.symm e)))
    (hf:∀ i j v,D.f i j v=D'.f (fun k=>i (es.symm k)) (fun e=>j (eb.symm e)) v):
    D.fullRead=D'.fullRead:=by
  rw [D.full_eq hy,D'.full_eq hy]
  apply nativeCommonTagCylinder D.localCylinder D'.localCylinder es eb hs hb
  intro i j
  change haarTagLocalRead y D.localQ D.f i j =
    haarTagLocalRead y D'.localQ D'.f (fun k=>i (es.symm k)) (fun e=>j (eb.symm e))
  unfold haarTagLocalRead
  rw [hq i j]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun v=>congrArg (fun z:ℂ=>z*(originalRawRosterDensity944 y (D'.localQ (fun k=>i (es.symm k)) (fun e=>j (eb.symm e))) v:ℂ)) (hf i j v))

end XuGap.ActualStationaryNativeCommonTagHaarCylinder944
end
#print axioms XuGap.ActualStationaryNativeCommonTagHaarCylinder944.NativeTagHaarData.full_eq
#print axioms XuGap.ActualStationaryNativeCommonTagHaarCylinder944.nativeCommonTagHaarCylinder

