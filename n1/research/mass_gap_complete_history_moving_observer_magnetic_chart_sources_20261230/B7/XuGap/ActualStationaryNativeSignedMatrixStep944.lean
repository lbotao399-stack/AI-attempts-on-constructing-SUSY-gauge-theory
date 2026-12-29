import XuGap.ActualStationaryNativeSignedRead944
import XuGap.ActualStationarySignedHistoryScalar944

/-! The literal original conditional signed *matrix* read on a
complete retained output. Every coefficient of the incoming
canonical exterior list is read by the same actual RawStep.
The finite slot roster is the actual full labeled exterior basis
or the corresponding complete physical source tuple. -/
namespace XuGap.ActualStationaryNativeSignedMatrixStep944
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link)
open XuGap.ActualStationaryNativeRawStepObserver944
open XuGap.ActualStationaryNativeSignedRead944
noncomputable section
variable {n m:ℕ} {A B T:Type} [Fintype A] [Fintype B] [Fintype T]
variable {p:Site m→Prop} {r:Link m→Prop} [DecidablePred p] [DecidablePred r]
variable {I:Type} [Fintype I] {J:Type*} [Fintype J] {y:ℝ}
variable {S O K H:Type*}[Fintype H]

def matrixRead
    (D:RawStep (n:=n) (A:=A) (B:=B) (T:=T) S O p r I J y)
    (M:S→O→K→H→ℂ)(F:O×H→ℂ)(x:S×K):ℂ:=
  D.read (fun o=>∑ b,M x.1 o x.2 b*F (o,b)) x.1

theorem matrixRead_homogeneous
    (D:RawStep (n:=n) (A:=A) (B:=B) (T:=T) S O p r I J y)
    (M:S→O→K→H→ℂ)(F:O×H→ℂ)(c:ℂ):
    matrixRead D M (fun x=>c*F x)=fun x=>c*matrixRead D M F x:=by
  funext x
  unfold matrixRead
  have h:(fun o=>∑ b,M x.1 o x.2 b*(c*F (o,b)))=
      fun o=>c*(∑ b,M x.1 o x.2 b*F (o,b)):=by
    funext o
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _=>by ring
  rw [h,actual_read_const_mul]

end
end XuGap.ActualStationaryNativeSignedMatrixStep944
#print axioms XuGap.ActualStationaryNativeSignedMatrixStep944.matrixRead_homogeneous
