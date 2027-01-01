import ActualOldNativeAffectedOwnerTransport432

/-! Actual positive path composition for the affected strong source:
M_f followed by the literal direct/transported fine curvature row.
The intermediate row is retained until its absolute coefficient sum
is priced; strong physical source columns are counted once. -/
namespace XuGap.ActualAffectedComposedTransport851
open ActualAffectedOwnerTransport851
open scoped BigOperators
noncomputable section
variable {I J K:Type}[Fintype I][Fintype K][DecidableEq K]

def pathPrice (P:I→J→ℝ)(L:K→I→ℝ)(k:K)(j:J):ℝ:=∑ i:I,|P i j| * |L k i|

omit [Fintype K] [DecidableEq K] in
theorem pathPriceNonneg (P:I→J→ℝ)(L:K→I→ℝ)(k:K)(j:J):0≤pathPrice P L k j:=
  Finset.sum_nonneg (fun _ _=>mul_nonneg (abs_nonneg _) (abs_nonneg _))

omit [DecidableEq K] in
theorem pathPriceRow (P:I→J→ℝ)(L:K→I→ℝ)(j:J)(Brow Lrow:ℝ)(hL:0≤Lrow)
    (hP:∑ i:I,|P i j|≤Brow)(hLrow:∀ i:I,∑ k:K,|L k i|≤Lrow):
    ∑ k:K,pathPrice P L k j≤Brow*Lrow:=by
  unfold pathPrice
  rw [Finset.sum_comm]
  calc
    _=∑ i:I,|P i j| *(∑ k:K,|L k i|):=by simp only [Finset.mul_sum]
    _≤∑ i:I,|P i j| *Lrow:=Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hLrow i) (abs_nonneg _))
    _≤_:=by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hP hL

omit [Fintype K] [DecidableEq K] in
theorem pathPriceColumn (P:I→J→ℝ)(L:K→I→ℝ)(A:Finset J)(k:K)(Bcol Lcol:ℝ)(hP:0≤Bcol)
    (hPcol:∀ i:I,∑ j∈A,|P i j|≤Bcol)(hLcol:∑ i:I,|L k i|≤Lcol):
    ∑ j∈A,pathPrice P L k j≤Bcol*Lcol:=by
  unfold pathPrice
  rw [Finset.sum_comm]
  calc
    _=∑ i:I,(∑ j∈A,|P i j|)*|L k i|:=by simp only [Finset.sum_mul]
    _≤∑ i:I,Bcol*|L k i|:=Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (hPcol i) (abs_nonneg _))
    _≤_:=by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hLcol hP

theorem actualAffectedComposedPrice (P:I→J→ℝ)(L:K→I→ℝ)(A:Finset J)(S:Finset K)
    (e:I→ℝ)(r:K→ℝ)(t Brow Bcol Lrow Lcol:ℝ)
    (ht:0≤t)(_hBr:0≤Brow)(hBc:0≤Bcol)(hLr:0≤Lrow)(hLc:0≤Lcol)
    (hr:∀ k:K,0≤r k)(hweak:∀ k:K,k∉S → r k≤t)
    (hSource:∀ i:I,|e i|≤∑ k:K,|L k i| *r k)
    (hProw:∀ j∈A,∑ i:I,|P i j|≤Brow)(hPcol:∀ i:I,∑ j∈A,|P i j|≤Bcol)
    (hLrow:∀ i:I,∑ k:K,|L k i|≤Lrow)(hLcol:∀ k∈S,∑ i:I,|L k i|≤Lcol):
    (∑ j∈A,∑ i:I,|P i j| * |e i|)≤
      t*(Brow*Lrow)*(A.card:ℝ)+(Bcol*Lcol)*(∑ k∈S,r k):=by
  classical
  have hstep:(∑ j∈A,∑ i:I,|P i j| * |e i|)≤∑ j∈A,∑ k:K,pathPrice P L k j*r k:=by
    apply Finset.sum_le_sum
    intro j _
    calc
      _≤∑ i:I,|P i j| *(∑ k:K,|L k i| *r k):=Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hSource i) (abs_nonneg _))
      _=_:=by
        unfold pathPrice
        simp only [Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hrSplit:∀ k:K,|r k|≤1*t+(if k∈S then r k else 0):=by
    intro k
    rw [abs_of_nonneg (hr k)]
    by_cases hk:k∈S
    · simp [hk]; linarith only [ht]
    · simpa [hk] using hweak k hk
  have hh:=transportSplit (pathPrice P L) r A S t 1 (Brow*Lrow) (Bcol*Lcol) r ht (by norm_num)
    (mul_nonneg hBc hLc) hrSplit (fun k _=>hr k)
    (fun j hj=>by simp only [abs_of_nonneg (pathPriceNonneg P L _ _)]; exact pathPriceRow P L j Brow Lrow hLr (hProw j hj) hLrow)
    (fun k hk=>by simp only [abs_of_nonneg (pathPriceNonneg P L _ _)]; exact pathPriceColumn P L A k Bcol Lcol hBc hPcol (hLcol k hk))
  simp only [abs_of_nonneg (pathPriceNonneg P L _ _),abs_of_nonneg (hr _),one_mul] at hh
  exact hstep.trans hh

end
end XuGap.ActualAffectedComposedTransport851
#print axioms XuGap.ActualAffectedComposedTransport851.pathPriceNonneg
#print axioms XuGap.ActualAffectedComposedTransport851.pathPriceRow
#print axioms XuGap.ActualAffectedComposedTransport851.pathPriceColumn
#print axioms XuGap.ActualAffectedComposedTransport851.actualAffectedComposedPrice

