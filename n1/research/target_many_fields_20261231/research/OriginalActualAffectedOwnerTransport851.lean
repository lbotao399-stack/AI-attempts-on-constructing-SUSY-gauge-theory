import OriginalActualOwnerMismatchDefectPrice851

/-! Shared affected-anchor positive transport sum: the bounded input
part is paid per affected coarse coordinate, but true strong input
columns are charged once over all affected target coordinates. This
is the actual (10.14) ordering, not a separate per-target strong sum. -/
namespace XuGap.ActualAffectedOwnerTransport851
open ActualSixPhysicalRows851
open scoped BigOperators Matrix
noncomputable section
variable {I J:Type}[Fintype I][Fintype J][DecidableEq I]

omit [Fintype J] in
theorem transportSplit (M:I→J→ℝ)(e:I→ℝ)(A:Finset J)(S:Finset I)
    (t Bsmall Brow Bcol:ℝ)(d:I→ℝ)(ht:0≤t)(hsmall:0≤Bsmall)(_hcol:0≤Bcol)
    (hSource:∀ i:I,|e i|≤Bsmall*t+(if i∈S then d i else 0))
    (hd:∀ i∈S,0≤d i)
    (hRow:∀ j∈A,∑ i:I,|M i j|≤Brow)
    (hCol:∀ i∈S,∑ j∈A,|M i j|≤Bcol):
    (∑ j∈A,∑ i:I,|M i j| * |e i|)≤
      Bsmall*t*Brow*(A.card:ℝ)+Bcol*(∑ i∈S,d i):=by
  classical
  have h₁:(∑ j∈A,∑ i:I,|M i j| * |e i|)≤
      ∑ j∈A,∑ i:I,|M i j| *(Bsmall*t+(if i∈S then d i else 0)):=by
    apply Finset.sum_le_sum
    intro j _
    exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hSource i) (abs_nonneg _))
  have h₂:(∑ j∈A,∑ i:I,|M i j| *(Bsmall*t+(if i∈S then d i else 0)))=
      (Bsmall*t)*(∑ j∈A,∑ i:I,|M i j|)+(∑ i∈S,(∑ j∈A,|M i j|)*d i):=by
    simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul]
    congr 1
    · simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    · rw [Finset.sum_comm]
      calc
        _ = ∑ i:I,if i∈S then ∑ j∈A,|M i j| * d i else 0:=by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi:i∈S <;> simp [hi]
        _ = _:=by
          rw [←Finset.sum_filter]
          have hs:(Finset.univ:Finset I).filter (fun i=>i∈S)=S:=by ext i; simp
          rw [hs]
  have h₃:(∑ j∈A,∑ i:I,|M i j|)≤Brow*(A.card:ℝ):=by
    calc
      _≤∑ j∈A,Brow:=Finset.sum_le_sum hRow
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul,mul_comm]
  have h₄:(∑ i∈S,(∑ j∈A,|M i j|)*d i)≤Bcol*(∑ i∈S,d i):=by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_right (hCol i hi) (hd i hi))
  rw [h₂] at h₁
  have h₅:=mul_le_mul_of_nonneg_left h₃ (mul_nonneg hsmall ht)
  nlinarith only [h₁,h₄,h₅]

end
end XuGap.ActualAffectedOwnerTransport851
#print axioms XuGap.ActualAffectedOwnerTransport851.transportSplit
