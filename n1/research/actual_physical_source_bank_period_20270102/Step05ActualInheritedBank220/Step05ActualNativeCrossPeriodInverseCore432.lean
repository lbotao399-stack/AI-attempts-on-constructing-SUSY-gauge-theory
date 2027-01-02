import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Step05ActualNativeFiniteWindowSum432
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Exact common finite-window resolvent comparison for two different
actual periods. No equality of entire matrices is used. The two
exterior losses remain explicit, on their own physical periods. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
variable {I J W:Type}[Fintype I][Fintype J][Fintype W][DecidableEq I][DecidableEq J]
variable (A:Matrix I I ℝ)(B:Matrix J J ℝ)(U:Matrix I I ℝ)(V:Matrix J J ℝ)
variable (e:W↪I)(f:W↪J)
def rawTopNativeCrossWindowDifference432(x y:W):ℝ:=
  ∑i:W,∑j:W,U (e x) (e i)*(B (f i) (f j)-A (e i) (e j))*V (f j) (f y)
def rawTopNativeCrossWindowTailRight432(x y:W):ℝ:=
  ∑i:W,∑j∈(Finset.univ:Finset J)\(Finset.univ.image f),
    U (e x) (e i)*B (f i) j*V j (f y)
def rawTopNativeCrossWindowTailLeft432(x y:W):ℝ:=
  ∑j:W,∑i∈(Finset.univ:Finset I)\(Finset.univ.image e),
    U (e x) i*A i (e j)*V (f j) (f y)

theorem rawTopNativeCrossWindowInverseIdentity432(x y:W)(hUA:U*A=1)(hBV:B*V=1):
    U (e x) (e y)-V (f x) (f y)=
    rawTopNativeCrossWindowDifference432 A B U V e f x y+
    rawTopNativeCrossWindowTailRight432 B U V e f x y-
    rawTopNativeCrossWindowTailLeft432 A U V e f x y:=by
  classical
  have hR(i:W):(∑j:W,B (f i) (f j)*V (f j) (f y))+
      (∑j∈(Finset.univ:Finset J)\(Finset.univ.image f),B (f i) j*V j (f y))=
      if i=y then 1 else 0:=by
    have h:=congrArg (fun M:Matrix J J ℝ=>M (f i) (f y)) hBV
    rw [Matrix.mul_apply,Matrix.one_apply] at h
    rw [←rawTopNativeFiniteWindowSplit432 f (fun q=>B (f i) q*V q (f y))]
    simpa using h
  have hL(j:W):(∑i:W,U (e x) (e i)*A (e i) (e j))+
      (∑i∈(Finset.univ:Finset I)\(Finset.univ.image e),U (e x) i*A i (e j))=
      if x=j then 1 else 0:=by
    have h:=congrArg (fun M:Matrix I I ℝ=>M (e x) (e j)) hUA
    rw [Matrix.mul_apply,Matrix.one_apply] at h
    rw [←rawTopNativeFiniteWindowSplit432 e (fun q=>U (e x) q*A q (e j))]
    simpa using h
  have h1:U (e x) (e y)=
      (∑i:W,∑j:W,U (e x) (e i)*B (f i) (f j)*V (f j) (f y))+
        rawTopNativeCrossWindowTailRight432 B U V e f x y:=by
    unfold rawTopNativeCrossWindowTailRight432
    rw [←Finset.sum_add_distrib]
    calc
      _=(∑i:W,U (e x) (e i)*(if i=y then 1 else 0)):=by simp
      _=∑i:W,U (e x) (e i)*((∑j:W,B (f i) (f j)*V (f j) (f y))+
              ∑j∈(Finset.univ:Finset J)\(Finset.univ.image f),B (f i) j*V j (f y)):=by simp_rw [hR]
      _=_:=by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_add,Finset.mul_sum,Finset.mul_sum]
        simp_rw [mul_assoc]
  have h2:V (f x) (f y)=
      (∑i:W,∑j:W,U (e x) (e i)*A (e i) (e j)*V (f j) (f y))+
        rawTopNativeCrossWindowTailLeft432 A U V e f x y:=by
    unfold rawTopNativeCrossWindowTailLeft432
    rw [Finset.sum_comm,←Finset.sum_add_distrib]
    calc
      _=(∑j:W,(if x=j then 1 else 0)*V (f j) (f y)):=by simp
      _=∑j:W,((∑i:W,U (e x) (e i)*A (e i) (e j))+
              ∑i∈(Finset.univ:Finset I)\(Finset.univ.image e),U (e x) i*A i (e j))*V (f j) (f y):=by simp_rw [hL]
      _=_:=by
        apply Finset.sum_congr rfl
        intro j _
        rw [add_mul,Finset.sum_mul,Finset.sum_mul]
  unfold rawTopNativeCrossWindowDifference432
  rw [h1,h2]
  simp_rw [mul_sub,sub_mul,Finset.sum_sub_distrib]
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossWindowInverseIdentity432
