import B7ActualOldPositiveRootHitSubsetPresum432
import B7ActualOldWeightedComplexMayerMajorant432
import ActualOldRatioActualWeightedEndpointTrace432

/-! Actual original same-Used distinct ordered ratio labels
and true complete structural root-hit subset. One positive
full weighted diagonal exponent, one weighted root
numerator. Both use actual native ratio label/injection and
same selected source. No independent path moment or volume.
Source-only actual native reentry. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualRatioEndpointEnvelope851
  XuGap.ActualSelectedWindowMean851 XuGap.ActualPhysicalWindowResidual851 Matrix
open scoped BigOperators Matrix
noncomputable section
variable {I G Γ:Type}[Fintype I][DecidableEq I][Fintype G][DecidableEq G]
  [Fintype Γ][DecidableEq Γ]
variable (A:Matrix G G ℝ)(O:NativeWindowRoster G)(src:G→ℝ)
variable (β:ℂ)(g:ℝ)(loc:I↪G)(lab:Γ↪RatioLabel G I)
variable (w:Γ→ℝ)(hw:∀γ,1≤w γ)
variable (root:Finset Γ)
local notation "wt"=>fun γ:Γ=>if γ∈root then w γ else 0
local notation "U" z γ=>ratioExponent A O src β g loc z (lab γ)
local notation "a" z γ=>w γ*‖U z γ‖
local notation "h" z γ=>w γ*‖selectedRatioMayer A O src β g loc lab γ z‖
local notation "diagB" v=>actualOldRatioWeightedTraceConstant432 A O src β g loc lab v
local notation "diagD" v=>actualOldRatioWeightedTraceDiag432 A O src β g loc lab v
local notation "E" v z=>diagB v+∑i:I,diagD v i*(z i)^2

theorem actualOldWeightedRatioRootNumerator432(z:I→ℝ):
    (∑γ∈root,a z γ)≤E wt z:=by
  have ht:∀γ,0≤wt γ:=by
    intro γ
    by_cases hg:γ∈root <;> simp [hg,(hw γ).trans' (by norm_num:0≤(1:ℝ))]
  have h0:=actualOldRatioWeightedTraceExponentBound432 A O src β g loc lab wt ht z
  simpa only [ite_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter] using h0

/-- Direct exact actual weighted Mayer majorant from the
strict generic complex exponential and real convexity
theorem. No caller fitted pointwise scalar. -/
theorem actualOldWeightedRatioRootHitTracePresum432(z:I→ℝ):
    (∑S∈(Finset.univ:Finset Γ).powerset.filter (fun S=>¬Disjoint S root),
      ∏γ∈S,h z γ)≤E wt z*Real.exp (E w z):=by
  have hw0:∀γ,0≤w γ:=fun γ=>(by norm_num:0≤(1:ℝ)).trans (hw γ)
  have hMajor:∀γ:Γ,h z γ≤Real.exp (a z γ)-1:=by
    intro γ
    simpa [selectedRatioMayer] using actualOldWeightedComplexMayerNorm432 (U z γ) (w γ) (hw γ)
  have hh0:∀γ∈(Finset.univ:Finset Γ),0≤h z γ∧h z γ≤Real.exp (a z γ)-1:=
    fun γ _=>⟨mul_nonneg (hw0 γ) (norm_nonneg _),hMajor γ⟩
  have ha0:∀γ∈(Finset.univ:Finset Γ),0≤a z γ:=
    fun γ _=>mul_nonneg (hw0 γ) (norm_nonneg _)
  have hb:=actualOldPositiveRootHitSubsetsBound432 Finset.univ root (fun γ=>a z γ)
    (fun γ=>h z γ) (Finset.subset_univ _) ha0 hh0
  have hR:=actualOldWeightedRatioRootNumerator432 A O src β g loc lab w hw root z
  have hJ:=actualOldRatioWeightedTraceExponentBound432 A O src β g loc lab w hw0 z
  have hr:0≤∑γ∈root,a z γ:=Finset.sum_nonneg (fun γ _=>mul_nonneg (hw0 γ) (norm_nonneg _))
  exact hb.trans (mul_le_mul hR (Real.exp_le_exp.mpr hJ) (Real.exp_nonneg _) (hr.trans hR))

end
end Step17Source.Occupied.Marked
