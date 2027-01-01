import ActualOldUncutPhysicalMixedPairCoreUnified432

/-! Exact original coarse physical noise inner product through full
native DFT; no omitted color, direction, or volume factor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
variable {M:ℕ+}
local instance noisePairM : NeZero M.val:=⟨M.ne_zero⟩

theorem rawTopNativeCoarseFourierPair432{K:Type}[Fintype K]
    (U V:HistAlias M.val→K→ℂ):
    (∑x:Site M.val,∑k:K,
      star (∑a:HistAlias M.val,actualOldNativeDFT432 M a x*U a k)*
      (∑b:HistAlias M.val,actualOldNativeDFT432 M b x*V b k))=
    (M.val:ℂ)^4*∑a:HistAlias M.val,∑k:K,star (U a k)*V a k:=by
  rw [Finset.sum_comm]
  have h(k:K)(a b:HistAlias M.val):
    (∑x:Site M.val,star (actualOldNativeDFT432 M a x*U a k)*
      (actualOldNativeDFT432 M b x*V b k))=
      (if a=b then (M.val:ℂ)^4 else 0)*(star (U a k)*V b k):=by
    simp only [star_mul]
    have he:(∑x:Site M.val,star (U a k)*star (actualOldNativeDFT432 M a x)*
      (actualOldNativeDFT432 M b x*V b k))=
      ∑x:Site M.val,(star (actualOldNativeDFT432 M a x)*actualOldNativeDFT432 M b x)*
        (star (U a k)*V b k):=by
      apply Finset.sum_congr rfl; intro x _; ring
    rw [he,←Finset.sum_mul,actualOldNativeDFTInner432]
  have hk(k:K):
    (∑x:Site M.val,
      star (∑a:HistAlias M.val,actualOldNativeDFT432 M a x*U a k)*
      (∑b:HistAlias M.val,actualOldNativeDFT432 M b x*V b k))=
      (M.val:ℂ)^4*∑a:HistAlias M.val,star (U a k)*V a k:=by
    simp_rw [star_sum,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s:=(Finset.univ:Finset (Site M.val))),h]
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp_rw [hk,←Finset.mul_sum]
  rw [Finset.sum_comm]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCoarseFourierPair432
