import HeldChart.Return
import KernelJets.Motion

/-! The actual transformed density in the old coordinates. There is one Haar factor per held link and three Lie dimensions per factor. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set
open scoped ENNReal

variable {J ι : Type} [Fintype J] [Fintype ι] (coord : J × Fin 3 ≃ ι)

variable [DecidableEq J] {E : Type}
    (s : Finset J) (u : E) (U : E → J → SU2) (a : E → J → Fin 3 → ℝ) {g : ℝ}
    {S : Set (ι → ℝ)}

variable (hg : 0 < g) (bound : domain coord s u a g S)

open MagneticGrid
variable [DecidableEq ι] (A : E → Matrix ι ι ℝ) (β : ℂ) (hp : (A u).PosDef) (hb : 0 < β.re)

omit [Fintype J] [DecidableEq J] [DecidableEq ι] in
include bound in
theorem factor_product (z : S) (w : E) :
    (∏ i, haar coord s u U a g z i u / haar coord s u U a g z i w) =
      ∏ i ∈ s, factor coord g (a u) (relative u U w) z.val i := by
  rw [← Finset.prod_coe_sort s (factor coord g (a u) (relative u U w) z.val)]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [original_haar coord s u U a bound]
  rfl

omit [Fintype J] in
include hg bound hp hb in
theorem pullback (z : S) (w : E) :
    originalJoinedDensity944 (A u)⁻¹ β z.val *
      KernelJets.change A u β (argument coord s u U a g) (haar coord s u U a g) g (3*s.card) z w =
    ((∏ i ∈ s, factor coord g (a u) (relative u U w) z.val i : ℝ) : ℂ) *
      originalJoinedDensity944 (A w)⁻¹ β (moving coord s u U a g w z.val) := by
  rw [KernelJets.change, KernelJets.held_ratio A u (argument coord s u U a g z) β (haar coord s u U a g z) (fun _ _ => density_pos _) hg,
    factor_product coord s u U a bound,original_argument coord s u U a hg bound,
    mul_left_comm, mul_div_cancel₀ _ (KernelJets.density_ne hp.inv β hb z.val)]
  rfl

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.factor_product
#print axioms XuGap.HeldChart.pullback
