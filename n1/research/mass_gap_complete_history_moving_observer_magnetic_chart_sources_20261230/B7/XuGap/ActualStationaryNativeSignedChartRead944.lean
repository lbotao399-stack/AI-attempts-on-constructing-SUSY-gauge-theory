import XuGap.ActualStationaryNativeSignedRead944
import XuGap.ActualStationaryNativeRawPairedStep944

/-! Actual signed coordinate read through a fixed related held
physical chart. Same original tag/Haar output relation; matrix
entries are within the actual complete observer, not new laws. -/
namespace XuGap.ActualStationaryNativeSignedChartRead944
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link)
open XuGap.ActualStationaryNativeRawStepObserver944
open XuGap.ActualStationaryNativeRawPairedStep944
open XuGap.ActualStationaryNativeSignedRead944
noncomputable section
variable {n m n' m':ℕ} {A B T T':Type} [Fintype A] [Fintype B] [Fintype T] [Fintype T']
variable {p:Site m→Prop} {r:Link m→Prop} {p':Site m'→Prop} {r':Link m'→Prop}
    [DecidablePred p] [DecidablePred r] [DecidablePred p'] [DecidablePred r']
variable {I:Type} [Fintype I] {J J':Type*} [Fintype J] [Fintype J'] {y:ℝ}
variable {S O S' O':Type*}
variable {K K':Type*}[Fintype K]

theorem actual_signed_chart_read
    (hy:0≤y)
    (D:RawStep (n:=n) (A:=A) (B:=B) (T:=T) S O p r I J y)
    (D':RawStep (n:=n') (A:=A) (B:=B) (T:=T') S' O' p' r' I J' y)
    (x:S)(x':S')(R:O→O'→Prop)(W:NativeStepMatch D D' x x' R)
    (F:K→O→ℂ)(F':K'→O'→ℂ)(C:K'→K→ℂ)
    (ha:∀ i k,D.Adm (fun o=>C i k*F k o))
    (hasum:∀ i,D.Adm (fun o=>∑ k,C i k*F k o)) (ha':∀ i,D'.Adm (F' i))
    (hread:∀ o o',R o o'→∀ i,F' i o'=∑ k,C i k*F k o):
    ∀ i,D'.read (F' i) x'=∑ k,C i k*D.read (F k) x:=by
  intro i
  have h:=nativeRawStep_related hy D D' x x' R
      (fun o=>∑ k,C i k*F k o) (F' i) (hasum i) (ha' i)
      (fun o o' ho=>(hread o o' ho i).symm) W.es W.eb W.g W.h W.hs W.hb W.hq W.hout
  rw [←h,actual_signed_read_finite_sum D (fun k o=>C i k*F k o) (ha i)]
  exact Finset.sum_congr rfl (fun k _=>actual_read_const_mul D (F k) (C i k) x)

end
end XuGap.ActualStationaryNativeSignedChartRead944
#print axioms XuGap.ActualStationaryNativeSignedChartRead944.actual_signed_chart_read
