import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! Actual scalar degree-k derivatives in the original physical
one-parameter field chart can be registered by a genuine positive
radius and absolute Taylor coefficients, not just formal symbols.
This receiver preserves the factorial convention. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open scoped BigOperators ENNReal NNReal

theorem rawTopOriginalPhysicalScalarDerivative432(f:ℝ→ℝ)(c:ℕ→ℝ)(r:NNReal)(hr:0<r)
    (hs:Summable (fun k=>‖c k‖*(r:ℝ)^k))
    (he:∀w:ℝ,w∈Metric.eball (0:ℝ) (r:ENNReal)→f w=∑'k,w^k*c k)(k:ℕ):
    iteratedFDeriv ℝ k f 0 (fun _=>1)/(Nat.factorial k:ℝ)=c k:=by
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
  have hd:=hf.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin k=> (1:ℝ))
  rw [hd]
  have hterm : p k (fun _=> (1:ℝ))=c k:=by
    rw [show p k (fun _=> (1:ℝ))=c k • (1:ℝ)^k by exact FormalMultilinearSeries.ofScalars_apply_eq c 1 k]
    simp
  simp only [hterm,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  apply (div_eq_iff (by positivity: (Nat.factorial k:ℝ)≠0)).mpr
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopOriginalPhysicalScalarDerivative432
