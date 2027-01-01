import Step05ActualOriginalScalarSeriesDerivative432
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Basic

/-! Native semantic scalar Taylor operations in the physical
one-parameter chart, with the original 1/k! convention.
These lemmas feed the direct physical fine-row scalar. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open scoped BigOperators ENNReal NNReal

def rawTopNormalizedTaylor432(f:ℝ→ℝ)(k:ℕ):ℝ:=iteratedDeriv k f 0/(Nat.factorial k:ℝ)

theorem rawTopNormalizedTaylorEq432(f:ℝ→ℝ)(k:ℕ):
    rawTopNormalizedTaylor432 f k =
      iteratedFDeriv ℝ k f 0 (fun _=>1)/(Nat.factorial k:ℝ):=by
  rw [rawTopNormalizedTaylor432,iteratedDeriv_eq_iteratedFDeriv]

theorem rawTopNormalizedTaylorProduct432(f g:ℝ→ℝ)(k:ℕ)
    (hf:ContDiffAt ℝ k f 0)(hg:ContDiffAt ℝ k g 0):
    rawTopNormalizedTaylor432 (f*g) k=
      ∑j∈Finset.range (k+1),rawTopNormalizedTaylor432 f j*rawTopNormalizedTaylor432 g (k-j):=by
  unfold rawTopNormalizedTaylor432
  rw [iteratedDeriv_mul hf hg,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk:j≤k:=Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hb: (k.choose j:ℝ)*(j.factorial:ℝ)*((k-j).factorial:ℝ)=(k.factorial:ℝ):=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  field_simp [show (k.factorial:ℝ)≠0 by positivity,show (j.factorial:ℝ)≠0 by positivity,
    show ((k-j).factorial:ℝ)≠0 by positivity]
  linear_combination (iteratedDeriv j f 0 *iteratedDeriv (k-j) g 0)*hb

theorem rawTopOriginalPhysicalScalarAnalytic432(f:ℝ→ℝ)(c:ℕ→ℝ)(r:NNReal)(hr:0<r)
    (hs:Summable (fun k=>‖c k‖*(r:ℝ)^k))
    (he:∀w:ℝ,w∈Metric.eball (0:ℝ) (r:ENNReal)→f w=∑'k,w^k*c k):
    AnalyticAt ℝ f 0:=by
  let p:=FormalMultilinearSeries.ofScalars ℝ c
  have hrp:(r:ENNReal)≤p.radius:=by
    apply p.le_radius_of_summable
    simpa [p,FormalMultilinearSeries.ofScalars_norm] using hs
  have hf:HasFPowerSeriesOnBall f p 0 (r:ENNReal):=by
    refine ⟨hrp,by exact_mod_cast hr,?_⟩
    intro y hy
    have hpp:=p.summable_norm_apply (Metric.eball_subset_eball hrp hy)
    have h:=hpp.of_norm.hasSum
    rw [zero_add,he y hy]
    convert h using 1
    change (∑'n,y^n*c n)=_
    apply tsum_congr
    intro n
    rw [show p n (fun _=>y)=c n • y^n by exact FormalMultilinearSeries.ofScalars_apply_eq c y n]
    simp [smul_eq_mul,mul_comm]
  exact hf.analyticAt

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNormalizedTaylorEq432
#print axioms Step17Source.Occupied.Marked.rawTopNormalizedTaylorProduct432
#print axioms Step17Source.Occupied.Marked.rawTopOriginalPhysicalScalarAnalytic432
