import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import ActualOldFrameExpGroupCore432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators Matrix.Norms.L2Operator

def rawTopFrameS432(v:Fin 3→ℝ):ℝ:=∑ i,v i^2

theorem rawTopFrameLieSq432(v:Fin 3→ℝ):
    actualFrameLie v^2=(-(rawTopFrameS432 v):ℂ) • (1:Mat2):=by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualFrameLie,rawTopFrameS432,colorBasis,Fin.sum_univ_three,
      Fin.sum_univ_two,Matrix.mul_apply,Complex.ext_iff] <;> ring_nf <;> simp [←Complex.ofReal_pow] <;> ring

theorem rawTopFrameEvenPow432(v:Fin 3→ℝ)(j:ℕ):
    actualFrameLie v^(2*j)=(-(rawTopFrameS432 v):ℂ)^j • (1:Mat2):=by
  rw [pow_mul,rawTopFrameLieSq432,smul_pow,one_pow]

theorem rawTopFrameOddPow432(v:Fin 3→ℝ)(j:ℕ):
    actualFrameLie v^(2*j+1)=(-(rawTopFrameS432 v):ℂ)^j • actualFrameLie v:=by
  rw [pow_succ,rawTopFrameEvenPow432,smul_mul_assoc,one_mul]

theorem rawTopFrameCosSeriesHasSum432(s:ℝ)(hs:0≤s):
    HasSum (fun j:ℕ=>((-1:ℝ)^j*s^j)/(Nat.factorial (2*j):ℝ)) (actualFrameCosSeries s):=by
  let r:=Real.sqrt s
  have hr:r^2=s:=Real.sq_sqrt hs
  have hh:=Real.hasSum_cos r
  rw [←actualFrameCosSquareEval r,hr] at hh
  convert hh using 1
  funext j
  rw [←hr,←pow_mul]

theorem rawTopFrameSincSeriesHasSum432(s:ℝ)(hs:0≤s):
    HasSum (fun j:ℕ=>((-1:ℝ)^j*s^j)/(Nat.factorial (2*j+1):ℝ)) (actualFrameSincSeries s):=by
  by_cases h0:s=0
  · subst s
    rw [actualFrameSincZero]
    convert (hasSum_ite_eq 0 (1:ℝ)) using 1
    funext j
    by_cases hj:j=0 <;> simp [hj]
  · let r:=Real.sqrt s
    have hr:r^2=s:=Real.sq_sqrt hs
    have hn:r≠0:=by intro hz;apply h0;rw [←hr,hz];ring
    have hh:=(Real.hasSum_sin r).div_const r
    rw [←actualFrameSincSquareEval r hn,hr] at hh
    have he:(fun j:ℕ=>((-1:ℝ)^j*s^j)/(Nat.factorial (2*j+1):ℝ))=
        (fun j:ℕ=> (-1:ℝ)^j*r^(2*j+1)/(Nat.factorial (2*j+1):ℝ)/r):=by
      funext j
      rw [←hr,←pow_mul,pow_succ r (2*j)]
      field_simp
    rw [he]
    exact hh

theorem rawTopFrameSeriesTermEven432(v:Fin 3→ℝ)(j:ℕ):
    ((Nat.factorial (2*j):ℂ)⁻¹) • actualFrameLie v^(2*j)=
      ((((-1:ℝ)^j*(rawTopFrameS432 v)^j)/(Nat.factorial (2*j):ℝ):ℝ):ℂ) • (1:Mat2):=by
  rw [rawTopFrameEvenPow432,smul_smul]
  congr 1
  push_cast
  rw [neg_eq_neg_one_mul,mul_pow,div_eq_mul_inv]
  ring

theorem rawTopFrameSeriesTermOdd432(v:Fin 3→ℝ)(j:ℕ):
    ((Nat.factorial (2*j+1):ℂ)⁻¹) • actualFrameLie v^(2*j+1)=
      ((((-1:ℝ)^j*(rawTopFrameS432 v)^j)/(Nat.factorial (2*j+1):ℝ):ℝ):ℂ) • actualFrameLie v:=by
  rw [rawTopFrameOddPow432,smul_smul]
  congr 1
  push_cast
  rw [neg_eq_neg_one_mul,mul_pow,div_eq_mul_inv]
  ring

/-- Exact actual REAL native iPauli cos/sinc group chart
equals the analytic Banach matrix exponential. -/
theorem rawTopActualFrameExpMatrix432(v:Fin 3→ℝ):
    actualFrameExp v=NormedSpace.exp (actualFrameLie v):=by
  have hs:0≤rawTopFrameS432 v:=by unfold rawTopFrameS432;positivity
  have hc:=(Complex.hasSum_ofReal.mpr (rawTopFrameCosSeriesHasSum432 _ hs)).smul_const (1:Mat2)
  have hd:=(Complex.hasSum_ofReal.mpr (rawTopFrameSincSeriesHasSum432 _ hs)).smul_const (actualFrameLie v)
  have H:=NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) (actualFrameLie v)
  have H':=(Nat.divModEquiv 2).symm.hasSum_iff.mpr H
  have H'' := H'.prod_fiberwise (fun k=>hasSum_fintype _)
  have hh:(fun j:ℕ=>∑ i:Fin 2,
        ((Nat.factorial (j*2+i.val):ℂ)⁻¹) • actualFrameLie v^(j*2+i.val))=
      (fun j=>((((-1:ℝ)^j*(rawTopFrameS432 v)^j)/(Nat.factorial (2*j):ℝ):ℝ):ℂ) • (1:Mat2)+
        ((((-1:ℝ)^j*(rawTopFrameS432 v)^j)/(Nat.factorial (2*j+1):ℝ):ℝ):ℂ) • actualFrameLie v):=by
    funext j
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero,Fin.val_one,add_zero]
    rw [mul_comm j 2,rawTopFrameSeriesTermEven432,rawTopFrameSeriesTermOdd432]
  change HasSum _ _ at H''
  have h:=hc.add hd
  have he:HasSum (fun j:ℕ=>∑ i:Fin 2,
        ((Nat.factorial (j*2+i.val):ℂ)⁻¹) • actualFrameLie v^(j*2+i.val))
      (NormedSpace.exp (actualFrameLie v)):=H''
  rw [hh] at he
  exact h.unique he

theorem rawTopActualFrameExpGroupMatrix432(v:Fin 3→ℝ):
    fundamental (actualFrameExpGroup v)=NormedSpace.exp (actualFrameLie v):=by
  rw [actualFrameExpGroupMatrix,rawTopActualFrameExpMatrix432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopActualFrameExpMatrix432
#print axioms Step17Source.Occupied.Marked.rawTopActualFrameExpGroupMatrix432
