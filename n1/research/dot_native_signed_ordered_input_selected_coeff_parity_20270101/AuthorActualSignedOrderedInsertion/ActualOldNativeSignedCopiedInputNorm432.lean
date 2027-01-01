import ActualOldNativeSignedInputInsertion432
/-! Uniform sup-norm price of the exact copied coarse directions and their
signed reentry. Neither copy multiplicity nor physical period appears. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualReplicaPlaquette851
open scoped Matrix BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualOldNativeCenteredReplicaInputNorm432(L:ℕ)(a:ActualFrameInput m):
    ‖actualOldNativeCenteredReplicaFrameInput432 (n:=n) L a‖≤‖a‖:=by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr
  intro q
  unfold actualOldNativeCenteredReplicaFrameInput432
  split
  · exact norm_le_pi_norm a _
  · simp

theorem actualOldNativeSignedFrameInputNorm432(U:Config n)(h:ActualOldNativeAffineChannel432)
    (a:ActualFrameInput n):
    ‖actualOldNativeSignedFrameInput432 U h a‖≤2*‖a‖:=by
  apply (pi_norm_le_iff_of_nonneg (by positivity:0≤2*‖a‖)).mpr
  intro q
  let e:=actualOldNativeAffineSignedStored432 h q.1
  by_cases hh:h.2 q.1.2=true
  · simp only [actualOldNativeSignedFrameInput432,hh,if_true]
    exact (norm_le_pi_norm a _).trans (by linarith [norm_nonneg a])
  · simp only [actualOldNativeSignedFrameInput432,hh,if_false]
    let v:Fin 3→ℝ:=fun c=>-a (e,c)
    let v':Fin 3→ℝ:=actualOldRootColorRotate432 (U e)⁻¹ v
    change ‖v' q.2‖≤2*‖a‖
    have hsum:∑c:Fin 3,(v' c)^2=∑c:Fin 3,(v c)^2:=actualOldAdjColorNorm432 _ _
    have hv (c:Fin 3): (v c)^2≤‖a‖^2:=by
      have hc:‖v c‖≤‖a‖:=by simpa [v] using norm_le_pi_norm a (e,c)
      rw [Real.norm_eq_abs] at hc
      rw [←sq_abs]
      nlinarith [abs_nonneg (v c),norm_nonneg a]
    have hle: (v' q.2)^2≤3*‖a‖^2:=calc
      _≤∑c:Fin 3,(v' c)^2:=Finset.single_le_sum (fun c _=>sq_nonneg (v' c)) (Finset.mem_univ _)
      _=∑c:Fin 3,(v c)^2:=hsum
      _≤∑_c:Fin 3,‖a‖^2:=Finset.sum_le_sum (fun c _=>hv c)
      _=_:=by simp
    rw [Real.norm_eq_abs]
    rw [←sq_abs] at hle
    nlinarith [abs_nonneg (v' q.2),norm_nonneg a]

theorem actualOldNativeSignedCopiedInputNorm432(L:ℕ)(V:Config m)
    (h:ActualOldNativeAffineChannel432)(a:ActualFrameInput m):
    ‖actualOldNativeSignedFrameInput432 (centeredReplica (n:=n) L V) h
        (actualOldNativeCenteredReplicaFrameInput432 (n:=n) L a)‖≤2*‖a‖:=
  (actualOldNativeSignedFrameInputNorm432 _ _ _).trans
    (mul_le_mul_of_nonneg_left (actualOldNativeCenteredReplicaInputNorm432 L a) (by norm_num))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCenteredReplicaInputNorm432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedCopiedInputNorm432
