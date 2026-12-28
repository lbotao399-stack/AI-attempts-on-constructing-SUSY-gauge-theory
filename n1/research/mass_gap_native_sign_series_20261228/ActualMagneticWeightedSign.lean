import XuGap.ActualMagneticKernelMoment
import XuGap.ActualMagneticGraphSeries
namespace XuGap.ActualMagneticWeightedSign
noncomputable section
open scoped BigOperators
open Filter Topology
open XuGap.ActualMagneticKernelMoment XuGap.ActualMagneticGraphSeries
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Actual finite weighted entry norm of each power of the path-swap
defect. This avoids importing an unproved Banach norm instance for
weighted finite matrices. -/
theorem weighted_defect_power (w:I→I→ℝ) (hw:∀ i j,0≤w i j)
    (hdiag:∀ i,w i i=1) (htri:∀ i j k,w i k≤w i j*w j k)
    (E:Matrix I I ℂ) (q:ℝ) (hq:0≤q)
    (hE:∀ i,∑ j,w i j*‖E i j‖≤q) (k:ℕ) (i:I) :
    ∑ j,w i j*‖(E^k) i j‖≤q^k := by
  induction k generalizing i with
  | zero =>
    simp [Matrix.one_apply,apply_ite,hdiag,Finset.sum_ite_eq']
  | succ k ih =>
    rw [pow_succ]
    simp_rw [Matrix.mul_apply]
    exact (weighted_row_comp w hw htri (E^k) E (q^k) q (by positivity) hq
      ih hE i).trans_eq (pow_succ q k).symm

/-- Weighted row bound on each actual finite Taylor tail, uniformly
in truncation. No weighted normed-ring instance is assumed. -/
theorem weighted_sign_finite_tail (w:I→I→ℝ) (hw:∀ i j,0≤w i j)
    (hdiag:∀ i,w i i=1) (htri:∀ i j k,w i k≤w i j*w j k)
    (E:Matrix I I ℂ) (q:ℝ) (hq:0≤q) (hq1:q<1)
    (hE:∀ i,∑ j,w i j*‖E i j‖≤q) (N:ℕ) (i:I) :
    ∑ j,w i j*‖∑ k ∈ Finset.range N,(signCoeff (k+1):ℂ)*(E^(k+1)) i j‖ ≤ q/(1-q) := by
  have h1 : ∑ j,w i j*‖∑ k ∈ Finset.range N,(signCoeff (k+1):ℂ)*(E^(k+1)) i j‖
      ≤ ∑ k ∈ Finset.range N, q^(k+1) := by
    calc
      _ ≤ ∑ j,∑ k ∈ Finset.range N,w i j*‖(signCoeff (k+1):ℂ)*(E^(k+1)) i j‖ := by
        apply Finset.sum_le_sum
        intro j hj
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw i j)
      _ = ∑ k ∈ Finset.range N,∑ j,w i j*‖(signCoeff (k+1):ℂ)*(E^(k+1)) i j‖ := Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.range N,q^(k+1) := by
        apply Finset.sum_le_sum
        intro k hk
        calc
          _ ≤ ∑ j,w i j*‖(E^(k+1)) i j‖ := by
            apply Finset.sum_le_sum
            intro j hj
            apply mul_le_mul_of_nonneg_left _ (hw i j)
            rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_right (signCoeff_abs_le _) (norm_nonneg _)).trans_eq (one_mul _)
          _ ≤ _ := weighted_defect_power w hw hdiag htri E q hq hE (k+1) i
  have hg : Summable (fun k:ℕ=>q^k) := summable_geometric_of_norm_lt_one
    (by simpa [Real.norm_eq_abs,abs_of_nonneg hq] using hq1)
  have hgt : Summable (fun k:ℕ=>q^(k+1)) := (summable_nat_add_iff 1).mpr hg
  calc
    _ ≤ ∑ k ∈ Finset.range N,q^(k+1) := h1
    _ ≤ ∑' k:ℕ,q^(k+1) := hgt.sum_le_tsum _ (fun k _=>by positivity)
    _ = q/(1-q) := by
      simp_rw [pow_succ]
      rw [tsum_mul_right,tsum_geometric_of_lt_one hq hq1,div_eq_mul_inv,mul_comm]

set_option maxHeartbeats 2000000 in
/-- Entrywise limit of the genuine sign correction. Each entry is
summable by the same row power estimate, then pass the finite root
sum through the limit. This realizes the absolute bound without
assuming a weighted matrix norm instance. -/
def weightedSignTail (E:Matrix I I ℂ) : Matrix I I ℂ :=
  fun i j=>∑' k:ℕ,(signCoeff (k+1):ℂ)*(E^(k+1)) i j

theorem weighted_sign_tail (w:I→I→ℝ) (hw:∀ i j,1≤w i j)
    (hdiag:∀ i,w i i=1) (htri:∀ i j k,w i k≤w i j*w j k)
    (E:Matrix I I ℂ) (q:ℝ) (hq:0≤q) (hq1:q<1)
    (hE:∀ i,∑ j,w i j*‖E i j‖≤q) (i:I) :
    ∑ j,w i j*‖weightedSignTail E i j‖≤q/(1-q) := by
  have hw0 (i j:I):0≤w i j := le_trans (by norm_num) (hw i j)
  have hg : Summable (fun k:ℕ=>q^k) := summable_geometric_of_norm_lt_one
    (by simpa [Real.norm_eq_abs,abs_of_nonneg hq] using hq1)
  have hgt : Summable (fun k:ℕ=>q^(k+1)) := (summable_nat_add_iff 1).mpr hg
  have hnorm (k:ℕ) (j:I) : ‖(signCoeff (k+1):ℂ)*(E^(k+1)) i j‖≤q^(k+1) := by
    have hpow := weighted_defect_power w hw0 hdiag htri E q hq hE (k+1) i
    have hset : w i j*‖(E^(k+1)) i j‖≤∑ l,w i l*‖(E^(k+1)) i l‖ :=
      Finset.single_le_sum (fun k _=>mul_nonneg (hw0 i k) (norm_nonneg _)) (Finset.mem_univ j)
    calc
      _ ≤ 1*‖(E^(k+1)) i j‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (signCoeff_abs_le _) (norm_nonneg _)
      _ ≤ w i j*‖(E^(k+1)) i j‖ := mul_le_mul_of_nonneg_right (hw i j) (norm_nonneg _)
      _ ≤ _ := hset.trans hpow
  have hlim (j:I) : Tendsto (fun N:ℕ=>∑ k ∈ Finset.range N,
      (signCoeff (k+1):ℂ)*(E^(k+1)) i j) atTop (𝓝 (weightedSignTail E i j)) := by
    exact (Summable.of_norm_bounded _ hgt (fun k=>hnorm k j)).hasSum.tendsto_sum_nat
  have hlim' (j:I) : Tendsto (fun N:ℕ=>w i j*‖∑ k ∈ Finset.range N,
      (signCoeff (k+1):ℂ)*(E^(k+1)) i j‖) atTop (𝓝 (w i j*‖weightedSignTail E i j‖)) :=
    tendsto_const_nhds.mul (hlim j).norm
  have htotal : Tendsto (fun N:ℕ=>∑ j,w i j*‖∑ k ∈ Finset.range N,
      (signCoeff (k+1):ℂ)*(E^(k+1)) i j‖) atTop
      (𝓝 (∑ j,w i j*‖weightedSignTail E i j‖)) :=
    tendsto_finset_sum _ (fun j _=>hlim' j)
  exact le_of_tendsto htotal (Eventually.of_forall fun N=>
    weighted_sign_finite_tail w hw0 hdiag htri E q hq hq1 hE N i)

theorem weighted_sign_tail_transpose (E:Matrix I I ℂ) (i j:I) :
    weightedSignTail E.transpose i j=weightedSignTail E j i := by
  unfold weightedSignTail
  apply tsum_congr
  intro k
  rw [←Matrix.transpose_pow]
  rfl

theorem weighted_sign_tail_col (w:I→I→ℝ) (hw:∀ i j,1≤w i j)
    (hdiag:∀ i,w i i=1) (htri:∀ i j k,w i k≤w i j*w j k)
    (E:Matrix I I ℂ) (q:ℝ) (hq:0≤q) (hq1:q<1)
    (hE:∀ j,∑ i,w i j*‖E i j‖≤q) (j:I) :
    ∑ i,w i j*‖weightedSignTail E i j‖≤q/(1-q) := by
  have h := weighted_sign_tail (fun i j=>w j i) (fun i j=>hw j i) hdiag
    (fun i j k=>by simpa [mul_comm] using htri k j i) E.transpose q hq hq1
    (fun j=>hE j) j
  simp_rw [weighted_sign_tail_transpose] at h
  exact h

/-- Actual weighted row and column bound on transported sign
correction S times the exact entrywise binomial tail at S²−1. -/
theorem weighted_transported_sign_error (w:I→I→ℝ) (hw:∀ i j,1≤w i j)
    (hdiag:∀ i,w i i=1) (htri:∀ i j k,w i k≤w i j*w j k)
    (S:Matrix I I ℂ) (q A:ℝ) (hq:0≤q) (hq1:q<1) (hA:0≤A)
    (hSr:∀ i,∑ j,w i j*‖S i j‖≤A) (hSc:∀ j,∑ i,w i j*‖S i j‖≤A)
    (hEr:∀ i,∑ j,w i j*‖(S*S-1) i j‖≤q)
    (hEc:∀ j,∑ i,w i j*‖(S*S-1) i j‖≤q) :
    (∀ i,∑ j,w i j*‖((S*weightedSignTail (S*S-1) : Matrix I I ℂ) i j)‖≤A*(q/(1-q))) ∧
    (∀ j,∑ i,w i j*‖((S*weightedSignTail (S*S-1) : Matrix I I ℂ) i j)‖≤A*(q/(1-q))) := by
  have hw0 (i j:I):0≤w i j := le_trans (by norm_num) (hw i j)
  have hq' : 0≤q/(1-q) := div_nonneg hq (by linarith)
  constructor
  · intro i
    simp_rw [Matrix.mul_apply]
    exact weighted_row_comp w hw0 htri S (weightedSignTail (S*S-1)) A (q/(1-q))
      hA hq' hSr (weighted_sign_tail w hw hdiag htri (S*S-1) q hq hq1 hEr) i
  · intro j
    simp_rw [Matrix.mul_apply]
    exact weighted_col_comp w hw0 htri S (weightedSignTail (S*S-1)) A (q/(1-q))
      hA hq' hSc (weighted_sign_tail_col w hw hdiag htri (S*S-1) q hq hq1 hEc) j

end
end XuGap.ActualMagneticWeightedSign

#print axioms XuGap.ActualMagneticWeightedSign.weighted_defect_power

#print axioms XuGap.ActualMagneticWeightedSign.weighted_sign_finite_tail

#print axioms XuGap.ActualMagneticWeightedSign.weighted_sign_tail

#print axioms XuGap.ActualMagneticWeightedSign.weighted_sign_tail_transpose
#print axioms XuGap.ActualMagneticWeightedSign.weighted_sign_tail_col
#print axioms XuGap.ActualMagneticWeightedSign.weighted_transported_sign_error
