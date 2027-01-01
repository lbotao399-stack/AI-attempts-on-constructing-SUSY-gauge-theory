import ActualOldNativeDetNeumannTrace432
import ActualOldNativeDetDerivativeAffineLog432
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
/-! Genuine finite log determinant identity: Jacobi derivative of
the exact I+tE and uniformly convergent Neumann expansion on t∈[0,1].
This is the signed u=0 covariance log series, not the shifted tail. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set Filter TopologicalSpace
open scoped Matrix Matrix.Norms.Operator BigOperators Topology
variable {I:Type}[Fintype I][DecidableEq I][Nonempty I]
theorem actualOldNativeDetLogSeries432
    (E:Matrix I I ℝ)(h:‖E‖<1):
    (∑'k:ℕ,(-1:ℝ)^k*Matrix.trace (E^(k+1))/(k+1))=Real.log ((1+E).det):=by
  have hEntry(A:Matrix I I ℝ)(i j:I): |A i j|≤‖A‖:=by
    rw [Matrix.linfty_opNorm_def]
    have h1:‖A i j‖₊≤∑k:I,‖A i k‖₊:=Finset.single_le_sum (f:=fun k:I=>‖A i k‖₊) (fun _ _=>zero_le) (Finset.mem_univ j)
    have h2:(∑k:I,‖A i k‖₊)≤(Finset.univ:Finset I).sup (fun i=>∑k:I,‖A i k‖₊):=
      Finset.le_sup (f:=fun i:I=>∑k:I,‖A i k‖₊) (Finset.mem_univ i)
    simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.mpr (h1.trans h2)
  have hTr(A:Matrix I I ℝ):‖Matrix.trace A‖≤(Fintype.card I:ℝ)*‖A‖:=by
    rw [Real.norm_eq_abs,Matrix.trace]
    calc
      _≤∑i:I,|A i i|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑i:I,‖A‖:=Finset.sum_le_sum (fun i _=>hEntry A i i)
      _=_:=by simp
  let f (k:ℕ):C(ℝ,ℝ):=⟨fun t=>((-1:ℝ)^k*Matrix.trace (E^(k+1)))*t^k,by fun_prop⟩
  let M (k:ℕ):ℝ:=(Fintype.card I:ℝ)*‖E‖*‖E‖^k
  have hM:Summable M:=(summable_geometric_of_lt_one (norm_nonneg _) h).mul_left _
  have hcap (k:ℕ)(t:ℝ)(ht:t∈Set.uIcc (0:ℝ) 1):‖f k t‖≤M k:=by
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
    have ht' : ‖t‖≤1:=by rw [Real.norm_of_nonneg ht.1];exact ht.2
    have ht0:‖t‖^k≤1:=by simpa using pow_le_pow_left₀ (norm_nonneg t) ht' k
    have htr:‖Matrix.trace (E^(k+1))‖≤(Fintype.card I:ℝ)*‖E‖^(k+1):=
      (hTr _).trans (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (Nat.cast_nonneg _))
    change ‖(-1:ℝ)^k*Matrix.trace (E^(k+1))*t^k‖≤M k
    rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_pow]
    calc
      _≤((Fintype.card I:ℝ)*‖E‖^(k+1))*1:=mul_le_mul htr ht0 (by positivity) (by positivity)
      _=M k:=by dsimp [M];rw [pow_succ];ring
  have hG (t:ℝ)(ht:t∈Set.uIcc (0:ℝ) 1):
      ((1+t•E).det:ℝ)≠0 ∧
       (∑'k:ℕ,f k t)=Matrix.trace ((1+t•E)⁻¹*E):=by
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
    have hn:‖t•E‖<1:=by
      rw [norm_smul,Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg E) ht.2).trans_lt h
    obtain ⟨hd,hs⟩:=actualOldNativeDetNeumannTrace432 E t hn
    refine ⟨hd,?_⟩
    convert hs.tsum_eq using 1
    congr 1
    ext k
    change (-1:ℝ)^k*Matrix.trace (E^(k+1))*t^k=(-t)^k*Matrix.trace (E^(k+1))
    rw [show -t=(-1:ℝ)*t by ring,mul_pow];ring
  have hUniform:=tendstoUniformlyOn_tsum hM hcap
  have hCont:ContinuousOn (fun t:ℝ=>∑'k:ℕ,f k t) (Set.uIcc 0 1):=
    hUniform.continuousOn ((Filter.Eventually.of_forall fun s:Finset ℕ=>
      (continuous_finsetSum s (fun n _=>(f n).continuous)).continuousOn).frequently)
  have hDiff:∀t∈Set.uIcc (0:ℝ) 1,HasDerivAt (fun s:ℝ=>Real.log ((1+s•E).det)) (∑'k:ℕ,f k t) t:=by
    intro t ht
    rw [(hG t ht).2]
    exact actualOldNativeDetDerivativeAffineLog432 1 E t (hG t ht).1
  have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt hDiff hCont.intervalIntegrable
  have hRestrict:Summable fun k:ℕ=>‖(f k).restrict (⟨Set.uIcc (0:ℝ) 1,isCompact_uIcc⟩:Compacts ℝ)‖:=by
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hM
    intro k
    exact (ContinuousMap.norm_le (f k |>.restrict (⟨Set.uIcc (0:ℝ) 1,isCompact_uIcc⟩:Compacts ℝ)) (by dsimp [M];positivity)).2 (fun x=>hcap k x.1 x.2)
  have hInt:=intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hRestrict
  calc
    _=(∑'k:ℕ,∫ t in (0:ℝ)..1,f k t):=by
      congr 1
      ext k
      change _=∫t in (0:ℝ)..1,((-1:ℝ)^k*Matrix.trace (E^(k+1)))*t^k
      rw [intervalIntegral.integral_const_mul,integral_pow]
      simp [div_eq_mul_inv]
    _=_:=hInt.trans (by simpa using hFTC)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetLogSeries432
