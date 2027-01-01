import Step05ActualRawTopPhysicalPathJetBridge432
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

/-- Actual RAW physical identity-chart ordered signed matrix
exponentials, every stored predecessor and occurrence retained.
Complex w is analytic extension of the same real chart. -/
def rawTopPhysicalPathExp432(A:RawTopPhysicalPotential432 n)(w:ℂ):
    Site n→List Step→Mat2
  | _,[]=>1
  | x,s::p=>NormedSpace.exp (w • rawTopPhysicalSignedMatrix432 A x s)*
      rawTopPhysicalPathExp432 A w (stepEnd x s) p

theorem rawTopPhysicalExpSeries432(B:Mat2)(w:ℂ):
    HasSum (fun k=>w^k • rawTopPhysicalExpCoeff432 B k)
      (NormedSpace.exp (w • B)):=by
  have hh: (fun k=>w^k • rawTopPhysicalExpCoeff432 B k)=
      (fun k=>((k.factorial:ℂ)⁻¹) • (w • B)^k):=by
    funext k
    simp [rawTopPhysicalExpCoeff432,smul_pow,smul_smul,mul_comm]
  rw [hh]
  exact NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) (w • B)

theorem rawTopPhysicalExpSeriesNorm432(B:Mat2)(w:ℂ):
    Summable (fun k=>‖w^k • rawTopPhysicalExpCoeff432 B k‖):=by
  have h:=NormedSpace.norm_expSeries_summable' (𝕂:=ℂ) (w • B)
  convert h using 1
  funext k
  simp [rawTopPhysicalExpCoeff432,smul_pow,smul_smul,mul_comm]

def rawTopPhysicalPotentialBound432(A:RawTopPhysicalPotential432 n):ℝ:=
  ∑ e:Link n,‖rawTopPhysicalStoredMatrix432 A e‖

theorem rawTopPhysicalPotentialBoundPos432(A:RawTopPhysicalPotential432 n):
    0≤rawTopPhysicalPotentialBound432 A:=by
  unfold rawTopPhysicalPotentialBound432
  positivity

theorem rawTopPhysicalPotentialEntryBound432(A:RawTopPhysicalPotential432 n)(e:Link n):
    ‖rawTopPhysicalStoredMatrix432 A e‖≤rawTopPhysicalPotentialBound432 A:=by
  unfold rawTopPhysicalPotentialBound432
  exact Finset.single_le_sum (fun i _=>norm_nonneg _) (Finset.mem_univ e)

theorem rawTopPhysicalPathSeriesNorm432(A:RawTopPhysicalPotential432 n)(w:ℂ)
    (x:Site n)(p:List Step):
    Summable (fun k=>‖w^k • rawTopPhysicalPathCoeff432 A x p k‖):=by
  let B:=rawTopPhysicalPotentialBound432 A
  apply Summable.of_nonneg_of_le (fun k=>norm_nonneg _) _
    (Real.summable_pow_div_factorial (‖w‖*((p.length:ℝ)*B)))
  intro k
  rw [norm_smul,norm_pow]
  calc
    _≤‖w‖^k*(((k.factorial:ℝ)⁻¹)*((p.length:ℝ)*B)^k):=
      mul_le_mul_of_nonneg_left
        (rawTopPhysicalPathCoeffPrice432 A x p k B (rawTopPhysicalPotentialBoundPos432 A)
          (rawTopPhysicalPotentialEntryBound432 A)) (by positivity)
    _=(‖w‖*((p.length:ℝ)*B))^k/(k.factorial:ℝ):=by
      rw [mul_pow,div_eq_mul_inv]
      ring

/-- Exact absolutely summable analytic series of the literal
actual signed physical ordered path matrix product. This
establishes the new physical coefficient source; it does not
assume the unavailable old ordinary F1/F2/F3 definitions. -/
theorem rawTopPhysicalPathSeries432(A:RawTopPhysicalPotential432 n)(w:ℂ)
    (x:Site n)(p:List Step):
    HasSum (fun k=>w^k • rawTopPhysicalPathCoeff432 A x p k)
      (rawTopPhysicalPathExp432 A w x p):=by
  induction p generalizing x with
  | nil=>
    have h:HasSum (fun k:ℕ=>if k=0 then (1:Mat2) else 0) 1:=hasSum_ite_eq 0 1
    convert h using 1
    · funext k
      by_cases hk:k=0 <;> simp [rawTopPhysicalPathCoeff432,hk]
    · rfl
  | cons s p ih=>
    let B:=rawTopPhysicalSignedMatrix432 A x s
    have h:=hasSum_sum_range_mul_of_summable_norm
      (rawTopPhysicalExpSeriesNorm432 B w)
      (rawTopPhysicalPathSeriesNorm432 A w (stepEnd x s) p)
    rw [(rawTopPhysicalExpSeries432 B w).tsum_eq,(ih (stepEnd x s)).tsum_eq] at h
    have hh:(fun k=>w^k • rawTopPhysicalPathCoeff432 A x (s::p) k)=
        (fun k=>∑ j∈Finset.range (k+1),
          (w^j • rawTopPhysicalExpCoeff432 B j)*
            (w^(k-j) • rawTopPhysicalPathCoeff432 A (stepEnd x s) p (k-j))):=by
      funext k
      simp only [rawTopPhysicalPathCoeff432,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [smul_mul_smul_comm,←pow_add,show j+(k-j)=k by
        have :=Finset.mem_range.mp hj;omega]
    rw [hh,rawTopPhysicalPathExp432]
    exact h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalPathSeries432
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalPathSeriesNorm432
