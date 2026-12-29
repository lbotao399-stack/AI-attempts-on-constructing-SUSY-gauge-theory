import XuGap.ActualStationaryWeightedGramProduct948

/-! Actual same-residual Neumann series. Weighted row and column
bounds are proved on each signed matrix power, and each entry series
is absolutely summable. No matrix-dimension factor. -/
noncomputable section
namespace XuGap.ActualStationaryWeightedGramSeries948
open scoped BigOperators Matrix
open Matrix
open XuGap.ActualStationaryWeightedGramProduct948
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem bound_identity (w:I→I→ℝ) (hdiag:∀ i,w i i=1):
    bound w (1:Matrix I I ℂ) 1 := by
  constructor
  · intro i
    unfold cost
    rw [Finset.sum_eq_single i]
    · simp [hdiag]
    · intro j _ h
      simp [Matrix.one_apply_ne h.symm]
    · simp
  · intro j
    unfold cost
    rw [Finset.sum_eq_single j]
    · simp [hdiag]
    · intro i _ h
      simp [Matrix.one_apply_ne h]
    · simp

theorem power_bound (w:I→I→ℝ) (hw:∀ i j,0≤w i j)
    (hdiag:∀ i,w i i=1) (ht:∀ i j k,w i k≤w i j*w j k)
    (E:Matrix I I ℂ) (q:ℝ) (hq:0≤q) (he:bound w E q) (n:ℕ):
    bound w (E^n) (q^n) := by
  induction n with
  | zero => simpa using bound_identity w hdiag
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact matrix_bound_mul w hw ht _ _ _ _ (pow_nonneg hq _) hq ih he

omit [DecidableEq I] in
theorem entry_bound (w:I→I→ℝ) (hw:∀ i j,1≤w i j)
    (A:Matrix I I ℂ) (C:ℝ) (hA:bound w A C) (i j:I):‖A i j‖≤C := by
  classical
  have hP:∀ k,0≤cost w A i k:=fun k=>mul_nonneg (by linarith [hw i k]) (norm_nonneg _)
  calc
    _=1*‖A i j‖:=by ring
    _≤cost w A i j:=mul_le_mul_of_nonneg_right (hw i j) (norm_nonneg _)
    _≤∑ k,cost w A i k:=Finset.single_le_sum (fun k _=>hP k) (Finset.mem_univ _)
    _≤_:=hA.1 i

def series (E:Matrix I I ℂ):Matrix I I ℂ:=fun i j=>∑' n:ℕ,(E^n) i j

theorem series_entry_summable (w:I→I→ℝ) (hw:∀ i j,1≤w i j)
    (hdiag:∀ i,w i i=1) (ht:∀ i j k,w i k≤w i j*w j k)
    (E:Matrix I I ℂ) (q:ℝ) (hq:0≤q) (hq1:q<1) (he:bound w E q) (i j:I):
    Summable (fun n:ℕ=>‖(E^n) i j‖) := by
  apply Summable.of_nonneg_of_le (fun n=>norm_nonneg _)
    (fun n=>entry_bound w hw _ _ (power_bound w (fun i j=>by linarith [hw i j]) hdiag ht E q hq he n) i j)
  exact summable_geometric_of_lt_one hq hq1

theorem series_bound (w:I→I→ℝ) (hw:∀ i j,1≤w i j)
    (hdiag:∀ i,w i i=1) (ht:∀ i j k,w i k≤w i j*w j k)
    (E:Matrix I I ℂ) (q:ℝ) (hq:0≤q) (hq1:q<1) (he:bound w E q):
    bound w (series E) (1-q)⁻¹ := by
  have hs(i j:I):Summable (fun n:ℕ=>‖(E^n) i j‖):=
    series_entry_summable w hw hdiag ht E q hq hq1 he i j
  have hp(n:ℕ):bound w (E^n) (q^n):=
    power_bound w (fun i j=>by linarith [hw i j]) hdiag ht E q hq he n
  have hpt(i j:I):cost w (series E) i j≤∑' n:ℕ,cost w (E^n) i j:=by
    unfold cost series
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hs i j)) (by linarith [hw i j])
  have hc(i j:I):Summable (fun n:ℕ=>cost w (E^n) i j):=(hs i j).mul_left _
  constructor
  · intro i
    calc
      _≤∑ j,∑' n:ℕ,cost w (E^n) i j:=Finset.sum_le_sum fun j _=>hpt i j
      _=∑' n:ℕ,∑ j,cost w (E^n) i j:=(Summable.tsum_finsetSum (fun j _=>hc i j)).symm
      _≤∑' n:ℕ,q^n:=by
        have hf:Summable (fun n:ℕ=>∑ j,cost w (E^n) i j):=Summable.of_nonneg_of_le
          (fun n=>Finset.sum_nonneg fun j _=>mul_nonneg (by linarith [hw i j]) (norm_nonneg _))
          (fun n=>(hp n).1 i) (summable_geometric_of_lt_one hq hq1)
        exact hf.tsum_le_tsum (fun n=>(hp n).1 i) (summable_geometric_of_lt_one hq hq1)
      _=_:=tsum_geometric_of_lt_one hq hq1
  · intro j
    calc
      _≤∑ i,∑' n:ℕ,cost w (E^n) i j:=Finset.sum_le_sum fun i _=>hpt i j
      _=∑' n:ℕ,∑ i,cost w (E^n) i j:=(Summable.tsum_finsetSum (fun i _=>hc i j)).symm
      _≤∑' n:ℕ,q^n:=by
        have hf:Summable (fun n:ℕ=>∑ i,cost w (E^n) i j):=Summable.of_nonneg_of_le
          (fun n=>Finset.sum_nonneg fun i _=>mul_nonneg (by linarith [hw i j]) (norm_nonneg _))
          (fun n=>(hp n).2 j) (summable_geometric_of_lt_one hq hq1)
        exact hf.tsum_le_tsum (fun n=>(hp n).2 j) (summable_geometric_of_lt_one hq hq1)
      _=_:=tsum_geometric_of_lt_one hq hq1

end XuGap.ActualStationaryWeightedGramSeries948
end
#print axioms XuGap.ActualStationaryWeightedGramSeries948.bound_identity
#print axioms XuGap.ActualStationaryWeightedGramSeries948.power_bound
#print axioms XuGap.ActualStationaryWeightedGramSeries948.entry_bound
#print axioms XuGap.ActualStationaryWeightedGramSeries948.series_entry_summable
#print axioms XuGap.ActualStationaryWeightedGramSeries948.series_bound
