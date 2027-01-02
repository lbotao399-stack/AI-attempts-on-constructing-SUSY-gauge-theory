import ActualOldNativeCanonicalRowSupportRadius432
import ActualOldNativeRatioMidpointInteriorRadius432
import ActualOldReversePhysicalAllWindowsUnified432
/-! Literal original physical selected Gram and actual own-window
sym covariance have genuine finite support, including complete
secondary ell and protected noise reads. The ratio E product
does not introduce a nonlocal independent inverse. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
 XuGap.ActualPhysicalWindowResidual851 XuGap.ActualFiniteSU2OverlapU01
 XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators
noncomputable section
variable {I G R X:Type}[Fintype G][DecidableEq G][Fintype R][PseudoMetricSpace X]
theorem actualOldNativeFullGramSparse432(w:Windows I G)(A:Rows G R)
    (anchorR:R→X)(anchorG:G→X)(B:ℝ)(hB:0≤B)
    (hL:∀a q,B<dist (anchorR a) (anchorG q)→A.L a q=0)
    (i j:G)(h:2*B<dist (anchorG i) (anchorG j)):
    fullSelectedGram w A i j=0:=by
  classical
  have hn:i≠j:=fun hh=>by subst j;rw [dist_self] at h;linarith
  unfold fullSelectedGram
  simp only [hn,and_false,if_false,add_zero]
  apply Finset.sum_eq_zero
  intro a _
  have hzero(q:G)(hq:B<dist (anchorR a) (anchorG q)):w.coeff A a q=0:=by
    simp [Windows.coeff,hL a q hq]
  by_cases hi:B<dist (anchorR a) (anchorG i)
  · rw [hzero i hi,zero_mul]
  · have hj:B<dist (anchorR a) (anchorG j):=by
      by_contra! hh
      have ht:=dist_triangle (anchorG i) (anchorR a) (anchorG j)
      rw [dist_comm (anchorG i) (anchorR a)] at ht
      linarith [le_of_not_gt hi]
    rw [hzero j hj,mul_zero]
variable (N M:ℕ+)(L:ℕ)
local instance b1RatioSparseGramCovN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1RatioSparseGramCovM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1RatioSparseGramCovMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "d"=>actualOldNativeColumnDist432 N M L
theorem actualOldNativePhysicalSymCovSparse432(hL:0<L)(hNM:N.val=L*M.val)(r:ℝ)(hr:0≤r)
    (A:Matrix Col Col ℝ)(i j:Col)(hd:r/10+2<d i j):
    actualSymCovariance A (actualOldReversePhysicalAllWindows432 (N:=N) L r) i j=0:=by
  let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
  have hi:i∉O.patch j:=by
    intro hm
    have h:=actualOldNativeOwnWindowInterior432 N M L hL hNM r hr j i hm
    exact (not_le_of_gt hd) (by simpa only [show d j i=d i j from dist_comm _ _] using h)
  have hj:j∉O.patch i:=by
    intro hm
    exact (not_le_of_gt hd) (actualOldNativeOwnWindowInterior432 N M L hL hNM r hr i j hm)
  change (1/2:ℝ)*(actualRtilde A O 0 i j+actualRtilde A O 0 j i)=0
  rw [actualExteriorColumn A O 0 j i hi,actualExteriorColumn A O 0 i j hj,add_zero,mul_zero]
theorem actualOldNativePhysicalRatioESparse432(hL:0<L)(hNM:N.val=L*M.val)(r:ℝ)(hr:0≤r)
    (Gram:Matrix Col Col ℝ)(B:ℝ)(hB:0≤B)
    (hG:∀i j,2*B<d i j→Gram i j=0)
    (i j:Col)(hd:2*B+(r/10+2)<d i j):
    (Gram*actualSymCovariance Gram (actualOldReversePhysicalAllWindows432 (N:=N) L r)-1) i j=0:=by
  have hn:i≠j:=fun he=>by
    subst j
    have hh:d i i=0:=dist_self _
    rw [hh] at hd
    linarith
  rw [Matrix.sub_apply,Matrix.one_apply,if_neg hn,sub_zero,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro q _
  by_cases hq:2*B<d i q
  · rw [hG i q hq,zero_mul]
  · have hj:r/10+2<d q j:=by
      by_contra! hh
      have ht:d i j≤d i q+d q j:=dist_triangle _ _ _
      linarith [le_of_not_gt hq]
    rw [actualOldNativePhysicalSymCovSparse432 N M L hL hNM r hr Gram q j hj,mul_zero]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFullGramSparse432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalSymCovSparse432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalRatioESparse432
