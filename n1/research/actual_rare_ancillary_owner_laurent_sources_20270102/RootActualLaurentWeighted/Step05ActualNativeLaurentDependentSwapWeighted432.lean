import Step05ActualNativeLaurentTensorLiftWeighted432

/-! True original dependent Laurent change of variables is the
same involution on the coupled integral exponent roster. Its length
price shrinks the absolute contour width by a dimension-fixed factor,
not a period factor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

theorem rawTopNativeActualLaurentDependentSwapLength432 {k:ℕ}
    (active:Finset (Fin k))(pivot:Fin k)(n:ActualStationaryLaurentExponent432 k):
    rawTopNativeLaurentLength432 (actualTensorDependentSwap432 active pivot n)≤
      (8*k+1)*rawTopNativeLaurentLength432 n:=by
  have h(q:Fin k×Fin 4):(actualTensorDependentSwap432 active pivot n q).natAbs≤2*rawTopNativeLaurentLength432 n:=by
    unfold actualTensorDependentSwap432
    split
    · split
      · rw [Int.natAbs_neg]
        exact (rawTopNativeLaurentCoordinateLength432 n q).trans (by omega)
      · have h1:=rawTopNativeLaurentCoordinateLength432 n q
        have h2:=rawTopNativeLaurentCoordinateLength432 n (pivot,q.2)
        omega
    · exact (rawTopNativeLaurentCoordinateLength432 n q).trans (by omega)
  change (∑q:Fin k×Fin 4, (actualTensorDependentSwap432 active pivot n q).natAbs)≤_
  refine (Finset.sum_le_sum (fun q _=>h q)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul]
  nlinarith

theorem rawTopNativeActualLaurentDependentSwapWeighted432 {k:ℕ}
    (active:Finset (Fin k))(pivot:Fin k)(hp:pivot∈active)
    (C:ActualStationaryTensorExterior432 k)(η:ℝ)(hη:0<η)
    (hC:rawTopNativeLaurentTensorWeighted432 C η):
    rawTopNativeLaurentTensorWeighted432 (fun n S=>C (actualTensorDependentSwap432 active pivot n) S) (η/(8*k+1)):=by
  intro S
  let τ:=actualTensorDependentSwap432 active pivot
  have hInv:Function.Involutive τ:=fun n=>actualTensorDependentSwapInvol432 active pivot hp n
  have hB:0<(8*k+1:ℝ):=by positivity
  have hW(n):rawTopNativeLaurentWeight432 (η/(8*k+1)) n≤rawTopNativeLaurentWeight432 η (τ n):=by
    unfold rawTopNativeLaurentWeight432
    apply Real.exp_le_exp.mpr
    have h:rawTopNativeLaurentLength432 n≤(8*k+1)*rawTopNativeLaurentLength432 (τ n):=by
      have h' :=rawTopNativeActualLaurentDependentSwapLength432 active pivot (τ n)
      change rawTopNativeLaurentLength432 (τ (τ n))≤_ at h'
      rw [hInv] at h'
      exact h'
    have h':(rawTopNativeLaurentLength432 n:ℝ)≤(8*k+1:ℝ)*rawTopNativeLaurentLength432 (τ n):=by exact_mod_cast h
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hB).mpr
    nlinarith [mul_le_mul_of_nonneg_left h' hη.le]
  have hs:Summable (fun n=>rawTopNativeLaurentWeight432 η (τ n)*|C (τ n) S|):=
    (hC S).comp_injective hInv.injective
  exact Summable.of_nonneg_of_le (fun _=>mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
    (fun n=>mul_le_mul_of_nonneg_right (hW n) (abs_nonneg _)) hs

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualLaurentDependentSwapLength432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualLaurentDependentSwapWeighted432
