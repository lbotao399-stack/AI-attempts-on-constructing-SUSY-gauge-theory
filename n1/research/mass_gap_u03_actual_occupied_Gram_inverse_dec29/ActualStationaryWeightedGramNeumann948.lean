import XuGap.ActualStationaryWeightedGramSeries948

/-! Exact inverse of the same physical Gram residual, using the signed
matrix series whose absolute cost is already bounded. Product with
the residual reindexes only n→n+1, never replaces physical reads. -/
noncomputable section
namespace XuGap.ActualStationaryWeightedGramNeumann948
open scoped BigOperators Matrix
open Matrix
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryWeightedGramSeries948
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem series_mul_right (E:Matrix I I ℂ)
    (hs:∀ i j,Summable (fun n:ℕ=>‖(E^n) i j‖)):
    series E*E=series E-1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.sub_apply]
  change ∑ k,(∑' n:ℕ,(E^n) i k)*E k j=(∑' n:ℕ,(E^n) i j)-(1:Matrix I I ℂ) i j
  have he:(∑ k,(∑' n:ℕ,(E^n) i k)*E k j)=∑' n:ℕ,(E^(n+1)) i j:=by
    simp_rw [←tsum_mul_right]
    rw [←Summable.tsum_finsetSum (fun k _=>(hs i k).of_norm.mul_right (E k j))]
    congr 1
  rw [he,(hs i j).of_norm.tsum_eq_zero_add,pow_zero]
  ring

theorem series_mul_left (E:Matrix I I ℂ)
    (hs:∀ i j,Summable (fun n:ℕ=>‖(E^n) i j‖)):
    E*series E=series E-1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.sub_apply]
  change ∑ k,E i k*(∑' n:ℕ,(E^n) k j)=(∑' n:ℕ,(E^n) i j)-(1:Matrix I I ℂ) i j
  have he:(∑ k,E i k*(∑' n:ℕ,(E^n) k j))=∑' n:ℕ,(E^(n+1)) i j:=by
    simp_rw [←tsum_mul_left]
    rw [←Summable.tsum_finsetSum (fun k _=>(hs k j).of_norm.mul_left (E i k))]
    congr 1
    funext n
    rw [pow_succ',Matrix.mul_apply]
  rw [he,(hs i j).of_norm.tsum_eq_zero_add,pow_zero]
  ring

theorem series_inverse (E:Matrix I I ℂ)
    (hs:∀ i j,Summable (fun n:ℕ=>‖(E^n) i j‖)):
    (1-E)*series E=1 ∧ series E*(1-E)=1 := by
  constructor
  · rw [sub_mul,one_mul,series_mul_left E hs]
    abel
  · rw [mul_sub,mul_one,series_mul_right E hs]
    abel

theorem residual_inverse (Z Q E:Matrix I I ℂ) (hE:Z*Q=1-E)
    (hs:∀ i j,Summable (fun n:ℕ=>‖(E^n) i j‖)):
    Z*(Q*series E)=1 := by rw [←mul_assoc,hE,(series_inverse E hs).1]

theorem actual_resolvent_bound (w:I→I→ℝ) (hw:∀ i j,1≤w i j)
    (hdiag:∀ i,w i i=1) (ht:∀ i j k,w i k≤w i j*w j k)
    (Z Q E:Matrix I I ℂ) (q C:ℝ) (hq:0≤q) (hq1:q<1) (hC:0≤C)
    (hE:Z*Q=1-E) (hQ:bound w Q C) (he:bound w E q):
    Z*(Q*series E)=1 ∧ bound w (Q*series E) (C/(1-q)) := by
  have hs:=series_entry_summable w hw hdiag ht E q hq hq1 he
  have hBound:=series_bound w hw hdiag ht E q hq hq1 he
  refine ⟨residual_inverse Z Q E hE hs,?_⟩
  rw [div_eq_mul_inv]
  exact matrix_bound_mul w (fun i j=>by linarith [hw i j]) ht _ _ _ _ hC
    (inv_nonneg.mpr (by linarith)) hQ hBound

theorem actual_resolvent_correction (w:I→I→ℝ) (hw:∀ i j,1≤w i j)
    (hdiag:∀ i,w i i=1) (ht:∀ i j k,w i k≤w i j*w j k)
    (Z Q E:Matrix I I ℂ) (q C:ℝ) (hq:0≤q) (hq1:q<1) (hC:0≤C)
    (hE:Z*Q=1-E) (hQ:bound w Q C) (he:bound w E q):
    let B:=Q*series E
    Z*B=1 ∧ B*Z=1 ∧ bound w B (C/(1-q)) ∧ bound w (B-Q) (C*q/(1-q)) := by
  obtain ⟨hInv,hBound⟩:=actual_resolvent_bound w hw hdiag ht Z Q E q C hq hq1 hC hE hQ he
  have hs:=series_entry_summable w hw hdiag ht E q hq hq1 he
  have hS:=series_bound w hw hdiag ht E q hq hq1 he
  have hp:=matrix_bound_mul w (fun i j=>by linarith [hw i j]) ht E (series E) q ((1-q)⁻¹)
    hq (inv_nonneg.mpr (by linarith)) he hS
  have hr:=matrix_bound_mul w (fun i j=>by linarith [hw i j]) ht Q (E*series E) C (q*(1-q)⁻¹)
    hC (mul_nonneg hq (inv_nonneg.mpr (by linarith))) hQ hp
  refine ⟨hInv,Matrix.mul_eq_one_comm.mp hInv,hBound,?_⟩
  rw [series_mul_left E hs,mul_sub,mul_one] at hr
  simpa [div_eq_mul_inv,mul_assoc] using hr

end XuGap.ActualStationaryWeightedGramNeumann948
end
#print axioms XuGap.ActualStationaryWeightedGramNeumann948.series_mul_right
#print axioms XuGap.ActualStationaryWeightedGramNeumann948.series_mul_left
#print axioms XuGap.ActualStationaryWeightedGramNeumann948.series_inverse
#print axioms XuGap.ActualStationaryWeightedGramNeumann948.residual_inverse
#print axioms XuGap.ActualStationaryWeightedGramNeumann948.actual_resolvent_bound

#print axioms XuGap.ActualStationaryWeightedGramNeumann948.actual_resolvent_correction
