import D4Bridge.MarginalSelectors
import D4Bridge.RescaledProbe

/-! The signed test and both marginal bounds use one marked link configuration and the same scalar vacuum integral. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open XuGap.MagneticGrid XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Config Site linkMeasure)
open XuGap.MagneticMixedDerivatives947 (MagCoord)

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {S : MagneticScales} {b : Micro S}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable {f g : MagCoord → ℝ}

theorem normalized_endpoint_nonnegative (b : Micro S) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (U : Config b.side) : 0 ≤ normalizedEndpoint b f g U := by
  unfold normalizedEndpoint endpointDensity
  rw [profile_row_eq]
  exact mul_nonneg (div_nonneg (sq_nonneg _) (vac_nonneg _))
    (mul_nonneg (gauge_positive _ _)
      (form_nonneg (site_nonnegative _) (fun i => hf _) (fun i => hg _)))

def markedBudget (b : Micro S) (f g : MagCoord → ℝ) (K : ℝ) : Prop :=
  endpointBudget (linkMeasure b.side) (normalizedEndpoint b f (f+g))
    (normalizedEndpoint b g (f+g)) K

theorem marked_budget_iff (b : Micro S) (hf : 0 ≤ f) (hg : 0 ≤ g)
    {r : ℝ} (hr : 0 < r) :
    markedBudget b f g r⁻¹ ↔ r ≤ commonWeight b f g :=
  budget_iff (normalized_endpoint_integrable b f (f+g))
    (normalized_endpoint_integrable b g (f+g))
    (Eventually.of_forall (normalized_endpoint_nonnegative b hf (add_nonneg hf hg)))
    (Eventually.of_forall (normalized_endpoint_nonnegative b hg (add_nonneg hf hg))) hr

def markedProbe (b : Micro S) (f g : MagCoord → ℝ) (a K : ℝ) : Prop :=
  sharedProbe (linkMeasure b.side) (normalizedEndpoint b f (f+g))
    (normalizedEndpoint b g (f+g)) a K

theorem marked_probe_weight (b : Micro S) (hf : 0 ≤ f) (hg : 0 ≤ g)
    {κ d u G : ℝ} (hk : 0 < κ) (hd : d ≤ κ / 2) (hu : u ≤ G)
    (p : markedProbe b f g (κ - d) (Real.exp u)) :
    (κ/2)^2 / Real.exp G ≤ commonWeight b f g :=
  (marked_budget_iff b hf hg (by positivity : 0 < (κ/2)^2 / Real.exp G)).mp
    (rescale_probe (half_pos hk) (by linarith) (Real.exp_le_exp.mpr hu) p)

#print axioms XuGap.NativeSchwartz.normalized_endpoint_nonnegative
#print axioms XuGap.NativeSchwartz.markedBudget
#print axioms XuGap.NativeSchwartz.marked_budget_iff
#print axioms XuGap.NativeSchwartz.markedProbe
#print axioms XuGap.NativeSchwartz.marked_probe_weight
end XuGap.NativeSchwartz
