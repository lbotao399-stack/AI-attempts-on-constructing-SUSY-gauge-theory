import XuGap.ActualMagneticWeightedSign
namespace XuGap.ActualMagneticGraphInverse
noncomputable section
open scoped BigOperators
open Filter Topology
open XuGap.ActualMagneticWeightedSign
variable {I:Type*} [Fintype I] [DecidableEq I]

def geomTail (E:Matrix I I ℂ) : Matrix I I ℂ :=
  fun i j=>∑' k:ℕ,((-E)^(k+1)) i j

theorem geom_entry_bound (w:I→I→ℝ) (hw:∀ i j,1≤w i j)
    (hdiag:∀ i,w i i=1) (htri:∀ i j k,w i k≤w i j*w j k)
    (E:Matrix I I ℂ) (q:ℝ) (hq:0≤q)
    (hE:∀ i,∑ j,w i j*‖E i j‖≤q) (k:ℕ) (i j:I) :
    ‖((-E)^k) i j‖≤q^k := by
  have hrow (i:I) : ∑ j,w i j*‖(-E : Matrix I I ℂ) i j‖≤q := by simpa using hE i
  have hp := weighted_defect_power w (fun i j=>(by norm_num : (0:ℝ)≤1).trans (hw i j))
    hdiag htri (-E) q hq hrow k i
  have hsingle : w i j*‖((-E)^k) i j‖≤∑ s,w i s*‖((-E)^k) i s‖ :=
    Finset.single_le_sum (fun s _=>mul_nonneg ((by norm_num : (0:ℝ)≤1).trans (hw i s)) (norm_nonneg _)) (Finset.mem_univ j)
  have he : ‖((-E)^k) i j‖≤w i j*‖((-E)^k) i j‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw i j) (norm_nonneg (((-E)^k) i j))
  exact he.trans (hsingle.trans hp)

theorem geomTail_row (w:I→I→ℝ) (hw:∀ i j,1≤w i j)
    (hdiag:∀ i,w i i=1) (htri:∀ i j k,w i k≤w i j*w j k)
    (E:Matrix I I ℂ) (q:ℝ) (hq:0≤q) (hq1:q<1)
    (hE:∀ i,∑ j,w i j*‖E i j‖≤q) (i:I) :
    ∑ j,w i j*‖geomTail E i j‖≤q/(1-q) := by
  have hrow (i:I) : ∑ j,w i j*‖(-E : Matrix I I ℂ) i j‖≤q := by simpa using hE i
  have hg : Summable (fun n:ℕ=>q^n) := summable_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs,abs_of_nonneg hq] using hq1)
  have ht := (summable_nat_add_iff 1).mpr hg
  have hN (j:I) : Summable (fun n:ℕ=>‖((-E)^(n+1)) i j‖) :=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>geom_entry_bound w hw hdiag htri E q hq hE (n+1) i j) ht
  have hW (j:I) : Summable (fun n:ℕ=>w i j*‖((-E)^(n+1)) i j‖) := (hN j).mul_left _
  calc
    _≤∑ j,w i j*∑' n:ℕ,‖((-E)^(n+1)) i j‖:=Finset.sum_le_sum
      (fun j _=>mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hN j)) ((by norm_num : (0:ℝ)≤1).trans (hw i j)))
    _=∑' n:ℕ,∑ j,w i j*‖((-E)^(n+1)) i j‖:=by
      simp_rw [←Summable.tsum_mul_left _ (hN _)]
      exact (Summable.tsum_finsetSum (fun j _=>hW j)).symm
    _≤∑' n:ℕ,q^(n+1):=by
      have hle (n:ℕ) : ∑ j,w i j*‖((-E)^(n+1)) i j‖≤q^(n+1):=
        weighted_defect_power w (fun i j=>(by norm_num : (0:ℝ)≤1).trans (hw i j))
          hdiag htri (-E) q hq hrow (n+1) i
      have hs : Summable (fun n:ℕ=>∑ j,w i j*‖((-E)^(n+1)) i j‖) :=
        Summable.of_nonneg_of_le (fun n=>Finset.sum_nonneg (fun j _=>mul_nonneg ((by norm_num:(0:ℝ)≤1).trans (hw i j)) (norm_nonneg _))) hle ht
      exact hs.tsum_le_tsum hle ht
    _=_:=by simp_rw [pow_succ]; rw [tsum_mul_right,tsum_geometric_of_lt_one hq hq1,div_eq_mul_inv,mul_comm]

theorem geomTail_transpose (E:Matrix I I ℂ) (i j:I) : geomTail E.transpose i j=geomTail E j i := by
  unfold geomTail
  apply tsum_congr
  intro n
  rw [←Matrix.transpose_neg,←Matrix.transpose_pow]
  rfl

theorem geomTail_col (w:I→I→ℝ) (hw:∀ i j,1≤w i j)
    (hdiag:∀ i,w i i=1) (htri:∀ i j k,w i k≤w i j*w j k)
    (E:Matrix I I ℂ) (q:ℝ) (hq:0≤q) (hq1:q<1)
    (hE:∀ j,∑ i,w i j*‖E i j‖≤q) (j:I) :
    ∑ i,w i j*‖geomTail E i j‖≤q/(1-q) := by
  have h := geomTail_row (fun i j=>w j i) (fun i j=>hw j i) hdiag
    (fun i j k=>by simpa [mul_comm] using htri k j i) E.transpose q hq hq1
    (fun j=>hE j) j
  simp_rw [geomTail_transpose] at h
  exact h

theorem geom_series (E:Matrix I I ℂ) (n:ℕ) :
    (1+E)*(∑ k∈Finset.range n,(-E)^k)=1-(-E)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ']
    noncomm_ring

theorem geomTail_inverse (w:I→I→ℝ) (hw:∀ i j,1≤w i j)
    (hdiag:∀ i,w i i=1) (htri:∀ i j k,w i k≤w i j*w j k)
    (E:Matrix I I ℂ) (q:ℝ) (hq:0≤q) (hq1:q<1)
    (hE:∀ i,∑ j,w i j*‖E i j‖≤q) :
    (1+E)*(1+geomTail E)=1 := by
  have hg : Summable (fun n:ℕ=>q^n) :=
    summable_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs,abs_of_nonneg hq] using hq1)
  have hs (i j:I) : Summable (fun k:ℕ=>((-E)^k) i j) :=
    Summable.of_norm_bounded (fun n:ℕ=>q^n) hg (geom_entry_bound w hw hdiag htri E q hq hE · i j)
  have hlim : Tendsto (fun n:ℕ=>∑ k∈Finset.range n,(-E)^k) atTop
      (𝓝 (1+geomTail E)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have h := (hs i j).hasSum.tendsto_sum_nat
    rw [(hs i j).tsum_eq_zero_add] at h
    -- remaining entry relation
    simpa [Matrix.sum_apply,geomTail,pow_zero] using h
  have hp : Tendsto (fun n:ℕ=>(-E)^n) atTop (𝓝 (0:Matrix I I ℂ)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _=>norm_nonneg _) (geom_entry_bound w hw hdiag htri E q hq hE · i j)
      hg.tendsto_atTop_zero
  have h1 : Tendsto (fun n:ℕ=>(1+E)*(∑ k∈Finset.range n,(-E)^k)) atTop (𝓝 ((1+E)*(1+geomTail E))) := tendsto_const_nhds.mul hlim
  have h2 : Tendsto (fun n:ℕ=>(1:Matrix I I ℂ)-(-E)^n) atTop (𝓝 (1-0)) := tendsto_const_nhds.sub hp
  simp_rw [geom_series] at h1
  exact tendsto_nhds_unique h1 (by simpa using h2)

theorem geomTail_inverse_right (w:I→I→ℝ) (hw:∀ i j,1≤w i j)
    (hdiag:∀ i,w i i=1) (htri:∀ i j k,w i k≤w i j*w j k)
    (E:Matrix I I ℂ) (q:ℝ) (hq:0≤q) (hq1:q<1)
    (hE:∀ i,∑ j,w i j*‖E i j‖≤q) :
    (1+geomTail E)*(1+E)=1 := by
  exact Matrix.mul_eq_one_comm.mp (geomTail_inverse w hw hdiag htri E q hq hq1 hE)

#print axioms geom_entry_bound
#print axioms geomTail_row
#print axioms geomTail_transpose
#print axioms geomTail_col
#print axioms geom_series
#print axioms geomTail_inverse
#print axioms geomTail_inverse_right
end
end XuGap.ActualMagneticGraphInverse
