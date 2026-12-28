import XuGap.TimeProduct
import XuGap.ActualFiniteBandUltralimit
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H J:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H) {m:ℕ} {C:ℝ} {b:ContDiffBump (0:ℝ)}
 (T:SeparatedFields J S.resolution.pieces m C b)
 (l:List J)
omit [CompleteSpace H] in
theorem actualCanonicalCut_input (n:ℕ) (v:H):
    ((S.resolution.input (n+1)).includeBand v:H)=S.cut (n+1:ℕ) v:=by
  change S.resolution.slice (n+1) v=_
  unfold UnitResolution.slice
  rw [show (∑ j∈Finset.range (n+1),S.resolution.band j)=
       ∑ j∈Finset.range (n+1),S.read (sliceSymbol j) from rfl,S.slice_sum _ (Nat.succ_pos _)]
omit [CompleteSpace H] in
theorem actualCanonicalCut_read (n:ℕ) (v:S.resolution.smooth):
    S.resolution.pieces.read (n+1) v=S.cut (n+1:ℕ) v:=by
  rw [S.resolution.read_eq]
  change (∑ j∈Finset.range (n+1),S.read (sliceSymbol j) v)=_
  rw [←ContinuousLinearMap.sum_apply,S.slice_sum _ (Nat.succ_pos _)]
omit [CompleteSpace H] in
theorem actualCanonicalCut_nesting (n k:ℕ) (hn:n≤k) (v:H):
    (S.resolution.input (k+1)).includeBand (S.cut (n+1:ℕ) v)=
      (S.resolution.input (n+1)).includeBand v:=by
  apply Subtype.ext
  rw [actualCanonicalCut_input,actualCanonicalCut_input,←ContinuousLinearMap.mul_apply,
    S.nested_reverse_actual]
  exact_mod_cast Nat.succ_le_succ hn
omit [CompleteSpace H] in
theorem actualCanonicalCut_read_nesting (n k:ℕ) (hn:n≤k) (v:S.resolution.smooth):
    S.cut (n+1:ℕ) (S.resolution.pieces.read (k+1) v)=S.resolution.pieces.read (n+1) v:=by
  rw [actualCanonicalCut_read,actualCanonicalCut_read,←ContinuousLinearMap.mul_apply,S.nested]
  exact_mod_cast Nat.succ_le_succ hn
variable (U:ℕ→H→L[ℂ]H)
 (hU:∀ n,T.AtTimeZero l (S.resolution.input (n+1)) (U n))
include hU in
theorem actualCanonicalSeparated_nested (n k:ℕ) (hn:n≤k):
    S.cut (n+1:ℕ)*U k*S.cut (n+1:ℕ)=U n:=by
  apply ContinuousLinearMap.ext
  intro v
  have hK: Tendsto (fun j:ℕ=>S.cut (n+1:ℕ)
      (S.resolution.pieces.read (k+1)
        (T.word timeLow l (2^(j+firstShell (n+1)+firstShell (k+1)))
          ((S.resolution.input (k+1)).includeBand (S.cut (n+1:ℕ) v)))))
      atTop (𝓝 (S.cut (n+1:ℕ) (U k (S.cut (n+1:ℕ) v)))):=
    ((S.cut (n+1:ℕ)).continuous.tendsto _).comp
      ((hU k (S.cut (n+1:ℕ) v)).comp (tendsto_add_atTop_nat (firstShell (n+1))))
  have hN:Tendsto (fun j:ℕ=>S.resolution.pieces.read (n+1)
      (T.word timeLow l (2^(j+firstShell (n+1)+firstShell (k+1))) ((S.resolution.input (n+1)).includeBand v)))
      atTop (𝓝 (U n v)):=by
    have h:=(hU n v).comp (tendsto_add_atTop_nat (firstShell (k+1)))
    simpa [Function.comp_def,add_assoc,add_comm,add_left_comm] using h
  simp_rw [actualCanonicalCut_nesting S n k hn v,actualCanonicalCut_read_nesting S n k hn] at hK
  simpa only [ContinuousLinearMap.mul_apply] using tendsto_nhds_unique hK hN
#print axioms XuGap.actualCanonicalCut_input
#print axioms XuGap.actualCanonicalCut_read
#print axioms XuGap.actualCanonicalCut_nesting
#print axioms XuGap.actualCanonicalCut_read_nesting
#print axioms XuGap.actualCanonicalSeparated_nested
end XuGap
