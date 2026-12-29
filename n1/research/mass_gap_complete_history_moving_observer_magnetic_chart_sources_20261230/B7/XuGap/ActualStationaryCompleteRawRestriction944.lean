import XuGap.ActualStationaryCompleteRawRead944
import XuGap.ActualStationaryNativeRawStepObserver944

/-! The older retained observer is exactly a restriction of the true
complete §7.1 tag/tree/link law. The converse requires actual factor
through retained site/bond tags and link coordinates, not a general
identity suppressing a tree-dependent physical coefficient. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteRawRestriction944
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link)
open XuGap.ActualStationaryNativeRawStepObserver944
open XuGap.ActualStationaryCompleteRawRead944

variable {n m:ℕ} {A B T:Type} [Fintype A] [Fintype B] [Fintype T]
variable {p:Site m→Prop} {r:Link m→Prop} [DecidablePred p] [DecidablePred r]
variable {I:Type}[Fintype I] {J:Type*}[Fintype J] {y:ℝ}
variable {S O:Type*}

def fullOfRetained
    (D:RawStep (n:=n) (A:=A) (B:=B) (T:=T) S O p r I J y):
    CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=I⊕J) S O y where
  U x := (D.base x).X.U
  s x := (D.base x).X.s
  b x := (D.base x).X.b
  t x := (D.base x).X.t
  Q x := (D.base x).Q
  out x R V := D.out x (fun k=>R.1 k) (fun e=>R.2.1 e) (V∘Sum.inl)
  hs x := (D.base x).X.hs
  hb x := (D.base x).X.hb
  ht x := (D.base x).X.ht
  Adm := D.Adm
  integral := D.integral

theorem fullOfRetained_read
    (D:RawStep (n:=n) (A:=A) (B:=B) (T:=T) S O p r I J y)
    (F:O→ℂ)(x:S): (fullOfRetained D).read F x=D.read F x:=rfl

end XuGap.ActualStationaryCompleteRawRestriction944
end
#print axioms XuGap.ActualStationaryCompleteRawRestriction944.fullOfRetained_read
