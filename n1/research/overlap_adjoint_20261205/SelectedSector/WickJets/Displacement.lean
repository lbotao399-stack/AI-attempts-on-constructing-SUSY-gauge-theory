import InteriorJets.Extension

/-! On a held coordinate use the protected logarithm minus the stationary mean divided by the original comparison coupling, as in November (12.6). Outside the held set the Gaussian coordinate stays fixed. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open Filter Topology
variable {ι E : Type} [Fintype ι] [DecidableEq ι] {chart : Set (ι → ℝ)}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {g R D : ℝ}

structure Displacement (chart : Set (ι → ℝ)) (K : ℕ) (u : E) (g R D : ℝ) where
  held : Finset ι
  offset : chart → ι → E → ℝ
  center : ∀ z i, i ∈ held → offset z i u = g * z.val i
  smooth : ∀ z i, i ∈ held → ContDiff ℝ K (offset z i)
  measured : ∀ i, i ∈ held → ∀ a, Measurable (fun z => offset z i a)
  velocity : ∀ᶠ a in 𝓝 u, ∀ z i, i ∈ held → ∀ k, 1 ≤ k → k ≤ K →
    ‖iteratedFDeriv ℝ k (offset z i) a‖ ≤ g * (R * D^k)

variable (Z : Displacement chart K u g R D) (hg : 0 < g) (hr : 0 ≤ R) (hd : 0 ≤ D)

def Displacement.argument (z : chart) (a : E) (i : ι) :=
  if i ∈ Z.held then Z.offset z i a / g else z.val i

omit [Fintype ι] in
include hg in
theorem Displacement.original (z : chart) : Z.argument z u = z.val := by
  funext i
  rw [Displacement.argument]
  split
  next h => rw [Z.center z i h,mul_div_cancel_left₀ _ hg.ne']
  rfl

theorem Displacement.diff (z : chart) : ContDiff ℝ K (Z.argument z) := by
  refine contDiff_pi.mpr fun i => ?_
  by_cases h : i ∈ Z.held
  · simp only [Displacement.argument,if_pos h]
    exact (Z.smooth z i h).div_const _
  · simp only [Displacement.argument,if_neg h]
    exact contDiff_const

omit [Fintype ι] in
theorem Displacement.measurable (a : E) : Measurable (fun z => Z.argument z a) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases h : i ∈ Z.held
  · simp only [Displacement.argument,if_pos h]
    exact (Z.measured i h a).div_const _
  · simp only [Displacement.argument,if_neg h]
    exact (measurable_pi_apply i).comp measurable_subtype_coe

end
end XuGap.WickJets
#print axioms XuGap.WickJets.Displacement
#print axioms XuGap.WickJets.Displacement.argument
#print axioms XuGap.WickJets.Displacement.original
#print axioms XuGap.WickJets.Displacement.diff
#print axioms XuGap.WickJets.Displacement.measurable
