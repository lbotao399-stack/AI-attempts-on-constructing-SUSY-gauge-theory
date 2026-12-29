import XuGap.ActualStationaryWeightedGramSeries948
import XuGap.ActualMagneticWeightedSign

/-! Actual inverse-square-root binomial tail, retaining original
coefficients and signed matrix powers. At the genuine flat source
E(0)=0, q(t)=O(|t|) makes the n≥3 tail O(|t|³) in the same
physical row/column norm. -/
set_option maxHeartbeats 1500000
noncomputable section
namespace XuGap.ActualStationaryNativeSignTail948
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualMagneticGraphSeries XuGap.ActualMagneticWeightedSign
open XuGap.ActualStationaryWeightedGramProduct948 XuGap.ActualStationaryWeightedGramSeries948
variable {I:Type*} [Fintype I] [DecidableEq I]

def tail (E:Matrix I I ℂ) (k:ℕ):Matrix I I ℂ:=
  fun i j=>∑' n:ℕ,(signCoeff (n+k):ℂ)*(E^(n+k)) i j

theorem coefficient_bound (n:ℕ) (z:ℂ):
    ‖(signCoeff n:ℂ)*z‖≤‖z‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (signCoeff_abs_le n) (norm_nonneg z)).trans_eq (one_mul _)

theorem tail_entry_summable (w:I→I→ℝ) (hw:∀ i j,1≤w i j)
    (hdiag:∀ i,w i i=1) (ht:∀ i j k,w i k≤w i j*w j k)
    (E:Matrix I I ℂ) (q:ℝ) (hq:0≤q) (hq1:q<1) (he:bound w E q) (k:ℕ) (i j:I):
    Summable (fun n:ℕ=>‖(signCoeff (n+k):ℂ)*(E^(n+k)) i j‖) := by
  have hs:=series_entry_summable w hw hdiag ht E q hq hq1 he i j
  exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>coefficient_bound (n+k) _)
    ((summable_nat_add_iff k).mpr hs)

theorem tail_bound (w:I→I→ℝ) (hw:∀ i j,1≤w i j)
    (hdiag:∀ i,w i i=1) (ht:∀ i j k,w i k≤w i j*w j k)
    (E:Matrix I I ℂ) (q:ℝ) (hq:0≤q) (hq1:q<1) (he:bound w E q) (k:ℕ):
    bound w (tail E k) (q^k/(1-q)) := by
  have hp(n:ℕ):bound w (E^(n+k)) (q^(n+k)):=
    power_bound w (fun i j=>by linarith [hw i j]) hdiag ht E q hq he _
  have hs(i j:I):Summable (fun n:ℕ=>‖(signCoeff (n+k):ℂ)*(E^(n+k)) i j‖):=
    tail_entry_summable w hw hdiag ht E q hq hq1 he k i j
  let f:=fun (i j:I) n=>w i j*‖(signCoeff (n+k):ℂ)*(E^(n+k)) i j‖
  have hf(i j:I):Summable (f i j):=(hs i j).mul_left _
  have hpt(i j:I):cost w (tail E k) i j≤∑' n:ℕ,f i j n:=by
    unfold cost tail f
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hs i j)) (by linarith [hw i j])
  have hcost(i j:I) (n:ℕ):f i j n≤cost w (E^(n+k)) i j:=
    mul_le_mul_of_nonneg_left (coefficient_bound _ _) (by linarith [hw i j])
  have hg:Summable (fun n:ℕ=>q^(n+k)):=(summable_nat_add_iff k).mpr (summable_geometric_of_lt_one hq hq1)
  have hgs:(∑' n:ℕ,q^(n+k))=q^k/(1-q):=by
    simp_rw [pow_add]
    rw [tsum_mul_right,tsum_geometric_of_lt_one hq hq1,div_eq_mul_inv,mul_comm]
  constructor
  · intro i
    have hrow(n:ℕ):(∑ j,f i j n)≤q^(n+k):=
      (Finset.sum_le_sum fun j _=>hcost i j n).trans ((hp n).1 i)
    have hS:Summable (fun n:ℕ=>∑ j,f i j n):=Summable.of_nonneg_of_le
      (fun n=>Finset.sum_nonneg fun j _=>mul_nonneg (by linarith [hw i j]) (norm_nonneg _)) hrow hg
    calc
      _≤∑ j,∑' n:ℕ,f i j n:=Finset.sum_le_sum fun j _=>hpt i j
      _=∑' n:ℕ,∑ j,f i j n:=(Summable.tsum_finsetSum (fun j _=>hf i j)).symm
      _≤∑' n:ℕ,q^(n+k):=hS.tsum_le_tsum hrow hg
      _=_:=hgs
  · intro j
    have hcol(n:ℕ):(∑ i,f i j n)≤q^(n+k):=
      (Finset.sum_le_sum fun i _=>hcost i j n).trans ((hp n).2 j)
    have hS:Summable (fun n:ℕ=>∑ i,f i j n):=Summable.of_nonneg_of_le
      (fun n=>Finset.sum_nonneg fun i _=>mul_nonneg (by linarith [hw i j]) (norm_nonneg _)) hcol hg
    calc
      _≤∑ i,∑' n:ℕ,f i j n:=Finset.sum_le_sum fun i _=>hpt i j
      _=∑' n:ℕ,∑ i,f i j n:=(Summable.tsum_finsetSum (fun i _=>hf i j)).symm
      _≤∑' n:ℕ,q^(n+k):=hS.tsum_le_tsum hcol hg
      _=_:=hgs

end XuGap.ActualStationaryNativeSignTail948
end
#print axioms XuGap.ActualStationaryNativeSignTail948.coefficient_bound
#print axioms XuGap.ActualStationaryNativeSignTail948.tail_entry_summable
#print axioms XuGap.ActualStationaryNativeSignTail948.tail_bound
