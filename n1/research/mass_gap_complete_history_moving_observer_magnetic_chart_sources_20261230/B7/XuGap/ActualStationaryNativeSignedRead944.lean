import XuGap.ActualStationaryNativeRawStepObserver944

/-! Signed coefficient read on the SAME actual raw conditional step,
not new probability kernels per marked source or coordinate. -/
namespace XuGap.ActualStationaryNativeSignedRead944
open MeasureTheory
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link gaugeHaar)
open XuGap.ActualStationaryNativeRawStepObserver944
open XuGap.ActualStationaryNativeCommonTagHaarCylinder944
open XuGap.ActualStationaryNativeCommonTagCylinder944
open XuGap.ActualStationaryNativeTagHaarGaugeCylinder944
open XuGap.ActualStationaryRawHaarGaugeChart944
noncomputable section
variable {n m:ℕ} {A B T:Type} [Fintype A] [Fintype B] [Fintype T]
variable {p:Site m→Prop} {r:Link m→Prop} [DecidablePred p] [DecidablePred r]
variable {I:Type} [Fintype I] {J:Type*} [Fintype J] {y:ℝ}
variable {S O:Type*}

theorem actual_read_const_mul
    (D:RawStep (n:=n) (A:=A) (B:=B) (T:=T) S O p r I J y)
    (F:O→ℂ)(c:ℂ)(x:S):D.read (fun o=>c*F o) x=c*D.read F x:=by
  unfold RawStep.read
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro R _
  simp only [mul_assoc,integral_const_mul]

theorem actual_signed_read_add
    (D:RawStep (n:=n) (A:=A) (B:=B) (T:=T) S O p r I J y)
    (F G:O→ℂ)(hF:D.Adm F)(hG:D.Adm G)(x:S):
    D.read (fun o=>F o+G o) x=D.read F x+D.read G x:=by
  unfold RawStep.read
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro R _
  simp only [add_mul]
  rw [integral_add (D.integral x F hF R) (D.integral x G hG R),add_mul]


theorem actual_signed_read_finite_sum {K:Type*}[Fintype K]
    (D:RawStep (n:=n) (A:=A) (B:=B) (T:=T) S O p r I J y)
    (F:K→O→ℂ)(hF:∀ k,D.Adm (F k))(x:S):
    D.read (fun o=>∑ k,F k o) x=∑ k,D.read (F k) x:=by
  unfold RawStep.read
  simp_rw [Finset.sum_mul]
  have h:∀ R:OriginalWholeTag944 m A B T,
      (∫ V:I⊕J→SU2, ∑ k,F k (D.out x (fun j=>R.1 j) (fun e=>R.2.1 e) (V ∘ Sum.inl))*
        (originalRawRosterDensity944 y ((D.base x).Q R) V:ℂ) ∂(Measure.pi fun _ :I⊕J=>gaugeHaar))=
      ∑ k, ∫ V:I⊕J→SU2, F k (D.out x (fun j=>R.1 j) (fun e=>R.2.1 e) (V ∘ Sum.inl))*
        (originalRawRosterDensity944 y ((D.base x).Q R) V:ℂ) ∂(Measure.pi fun _ :I⊕J=>gaugeHaar):=by
    intro R
    exact integral_finset_sum Finset.univ (fun k _=>D.integral x (F k) (hF k) R)
  simp_rw [h,Finset.sum_mul]
  rw [Finset.sum_comm]

end
end XuGap.ActualStationaryNativeSignedRead944
#print axioms XuGap.ActualStationaryNativeSignedRead944.actual_read_const_mul
#print axioms XuGap.ActualStationaryNativeSignedRead944.actual_signed_read_add

#print axioms XuGap.ActualStationaryNativeSignedRead944.actual_signed_read_finite_sum
