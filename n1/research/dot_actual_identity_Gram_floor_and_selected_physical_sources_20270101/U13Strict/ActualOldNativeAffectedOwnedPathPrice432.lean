import ActualOldNativeAffectedComposedTransport432

/-! Affected original owner: when a true strong raw source lies outside
this owner, every complete physical two-step path occurrence to an
assigned affected target is zero by the actual H5 numerical range.
Only on this exact support premise may its r value be clipped in the
positive comparison. No other exterior weak coordinate is discarded. -/
namespace XuGap.ActualAffectedOwnedPathPrice851
open ActualAffectedComposedTransport851 ActualAffectedOwnerTransport851
open scoped BigOperators
noncomputable section
variable {I J K:Type}[Fintype I][Fintype K][DecidableEq K]

omit [Fintype K] [DecidableEq K] in
theorem actualOutsidePathZero (P:I→J→ℝ)(L:K→I→ℝ)(k:K)(j:J)
    (h:∀ i:I,P i j=0 ∨ L k i=0):pathPrice P L k j=0:=by
  unfold pathPrice
  apply Finset.sum_eq_zero
  intro i _
  rcases h i with h'|h' <;> simp [h']

theorem actualOwnedAffectedPrice (P:I→J→ℝ)(L:K→I→ℝ)(A:Finset J)(Owner:Finset K)
    (e:I→ℝ)(r:K→ℝ)(t Brow Bcol Lrow Lcol:ℝ)
    (ht:0≤t)(_hBr:0≤Brow)(hBc:0≤Bcol)(hLr:0≤Lrow)(hLc:0≤Lcol)
    (hr:∀ k:K,0≤r k)
    (hSource:∀ i:I,|e i|≤∑ k:K,|L k i| * r k)
    (hProw:∀ j∈A,∑ i:I,|P i j|≤Brow)(hPcol:∀ i:I,∑ j∈A,|P i j|≤Bcol)
    (hLrow:∀ i:I,∑ k:K,|L k i|≤Lrow)(hLcol:∀ k∈Owner, t<r k → ∑ i:I,|L k i|≤Lcol)
    (hClosure:∀ j∈A,∀ k:K,k∉Owner → t<r k → ∀ i:I,P i j=0 ∨ L k i=0):
    (∑ j∈A,∑ i:I,|P i j| * |e i|)≤
      t*(Brow*Lrow)*(A.card:ℝ)+(Bcol*Lcol)*(∑ k∈Owner.filter (fun k=>t<r k),r k):=by
  classical
  let S:=Owner.filter (fun k=>t<r k)
  let r':K→ℝ:=fun k=>if k∈S then r k else min t (r k)
  have hnon:∀ k:K,0≤r' k:=by
    intro k
    dsimp [r']
    split
    · exact hr k
    · exact le_min ht (hr k)
  have hweak:∀ k:K,k∉S → r' k≤t:=by intro k hk; simp [r',hk]
  have hstep:(∑ j∈A,∑ i:I,|P i j| * |e i|)≤∑ j∈A,∑ k:K,pathPrice P L k j*r' k:=by
    apply Finset.sum_le_sum
    intro j hj
    calc
      _≤∑ i:I,|P i j| *(∑ k:K,|L k i| * r k):=Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hSource i) (abs_nonneg _))
      _=∑ k:K,pathPrice P L k j*r k:=by
        unfold pathPrice
        simp only [Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro i _; ring
      _=_:=by
        apply Finset.sum_congr rfl
        intro k _
        by_cases htk:t<r k
        · by_cases hk:k∈Owner
          · have hkS:k∈S:=Finset.mem_filter.mpr ⟨hk,htk⟩
            simp [r',hkS]
          · rw [actualOutsidePathZero P L k j (hClosure j hj k hk htk),zero_mul,zero_mul]
        · have hle:r k≤t:=le_of_not_gt htk
          have hr':r' k=r k:=by dsimp [r']; split <;> simp [min_eq_right hle]
          rw [hr']
  have hSplit:∀ k:K,|r' k|≤1*t+(if k∈S then r' k else 0):=by
    intro k
    rw [abs_of_nonneg (hnon k)]
    by_cases hk:k∈S
    · simp [hk]; linarith only [ht]
    · simpa [hk] using hweak k hk
  have hh:=transportSplit (pathPrice P L) r' A S t 1 (Brow*Lrow) (Bcol*Lcol) r' ht (by norm_num)
    (mul_nonneg hBc hLc) hSplit (fun k _=>hnon k)
    (fun j hj=>by simp only [abs_of_nonneg (pathPriceNonneg P L _ _)]; exact pathPriceRow P L j Brow Lrow hLr (hProw j hj) hLrow)
    (fun k hk=>by
      simp only [abs_of_nonneg (pathPriceNonneg P L _ _)]
      have h:=Finset.mem_filter.mp hk
      exact pathPriceColumn P L A k Bcol Lcol hBc hPcol (hLcol k h.1 h.2))
  simp only [abs_of_nonneg (pathPriceNonneg P L _ _),abs_of_nonneg (hnon _),one_mul] at hh
  have hsum:(∑ k∈S,r' k)=∑ k∈S,r k:=Finset.sum_congr rfl (fun k hk=>by simp [r',hk])
  rw [hsum] at hh
  exact hstep.trans hh

end
end XuGap.ActualAffectedOwnedPathPrice851
#print axioms XuGap.ActualAffectedOwnedPathPrice851.actualOutsidePathZero
#print axioms XuGap.ActualAffectedOwnedPathPrice851.actualOwnedAffectedPrice

