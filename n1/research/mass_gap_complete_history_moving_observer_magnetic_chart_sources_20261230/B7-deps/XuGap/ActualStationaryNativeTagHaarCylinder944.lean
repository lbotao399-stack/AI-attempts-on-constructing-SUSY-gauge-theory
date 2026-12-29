import XuGap.ActualStationaryNativeCommonTagCylinder944
import XuGap.OriginalNativeRawLinkMarginal944

/-! One actual raw native field/tag cylinder: integrate omitted Haar
link coordinates at fixed entire shared physical tag first, then apply
the exact retained tag marginal. Actual local coarse predictor is the
original Q on a fixed completion, proven independent of omitted tags.
No normalized interacting signed factor is removed. -/
noncomputable section
namespace XuGap.ActualStationaryNativeTagHaarCylinder944
open MeasureTheory
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar Site Link Config)
open XuGap.ActualStationaryTagRestriction944
open XuGap.ActualStationaryNativeCommonTagCylinder944
variable {n m:ℕ} {A B T:Type} [Fintype A] [Fintype B] [Fintype T]
variable {p:Site m→Prop} {r:Link m→Prop} [DecidablePred p] [DecidablePred r]
variable {I J:Type*} [Fintype I] [Fintype J]

def localQCompletion
    (Q:OriginalWholeTag944 m A B T→I⊕J→SU2)
    (a₀:A) (b₀:B) (t₀:T) (i:{y:Site m//p y}→A) (j:{e:Link m//r e}→B) : I→SU2:=
  Q (extendRetained p a₀ i,extendRetained r b₀ j,t₀) ∘ Sum.inl

omit [Fintype A] [Fintype B] [Fintype T] [Fintype I] [Fintype J] in
theorem localQCompletion_same
    (Q:OriginalWholeTag944 m A B T→I⊕J→SU2)
    (a₀:A) (b₀:B) (t₀:T)
    (h:∀ R R':OriginalWholeTag944 m A B T,
      (∀ y,p y→R.1 y=R'.1 y)→(∀ e,r e→R.2.1 e=R'.2.1 e)→
      Q R ∘ Sum.inl=Q R' ∘ Sum.inl)
    (R:OriginalWholeTag944 m A B T):
    Q R ∘ Sum.inl=localQCompletion (p:=p) (r:=r) Q a₀ b₀ t₀
      (fun y=>R.1 y) (fun e=>R.2.1 e):=by
  apply h
  · intro y hy;simp [extendRetained,hy]
  · intro e he;simp [extendRetained,he]

def haarTagLocalRead (y:ℝ) (q:({y:Site m//p y}→A)→({e:Link m//r e}→B)→I→SU2)
    (f:({y:Site m//p y}→A)→({e:Link m//r e}→B)→(I→SU2)→ℂ)
    (i:{y:Site m//p y}→A) (j:{e:Link m//r e}→B):ℂ:=
  ∫ v:I→SU2,f i j v*(originalRawRosterDensity944 y (q i j) v:ℂ)
    ∂(Measure.pi fun _ :I=>gaugeHaar)

theorem nativeTagHaarCylinder_read
    (X:NativeTagCylinder (n:=n) (A:=A) (B:=B) (T:=T) p r)
    (y:ℝ) (hy:0≤y) (Q:OriginalWholeTag944 m A B T→I⊕J→SU2)
    (a₀:A) (b₀:B) (t₀:T)
    (h:∀ R R':OriginalWholeTag944 m A B T,
      (∀ k,p k→R.1 k=R'.1 k)→(∀ e,r e→R.2.1 e=R'.2.1 e)→
      Q R ∘ Sum.inl=Q R' ∘ Sum.inl)
    (f:({k:Site m//p k}→A)→({e:Link m//r e}→B)→(I→SU2)→ℂ)
    (hi:∀ R,Integrable (fun V:I⊕J→SU2=>f (fun k=>R.1 k) (fun e=>R.2.1 e) (V ∘ Sum.inl)*
        (originalRawRosterDensity944 y (Q R) V:ℂ)) (Measure.pi fun _ :I⊕J=>gaugeHaar)):
    (∑ R:OriginalWholeTag944 m A B T,
      (∫ V:I⊕J→SU2,f (fun k=>R.1 k) (fun e=>R.2.1 e) (V ∘ Sum.inl)*
        (originalRawRosterDensity944 y (Q R) V:ℂ) ∂(Measure.pi fun _ :I⊕J=>gaugeHaar))*
        (originalWholeWeight944 X.s X.b X.t X.U R:ℂ))=
      ({X with f:=haarTagLocalRead y (localQCompletion Q a₀ b₀ t₀) f}:NativeTagCylinder (n:=n) (A:=A) (B:=B) (T:=T) p r).full:=by
  unfold NativeTagCylinder.full
  apply Finset.sum_congr rfl
  intro R _
  rw [originalRawRosterMarginal944 y hy (Q R) _ (hi R)]
  rw [localQCompletion_same Q a₀ b₀ t₀ h R]
  rfl

end XuGap.ActualStationaryNativeTagHaarCylinder944
end
#print axioms XuGap.ActualStationaryNativeTagHaarCylinder944.localQCompletion_same
#print axioms XuGap.ActualStationaryNativeTagHaarCylinder944.nativeTagHaarCylinder_read

