import TargetStressTransfer.Difference
import TargetStressTransfer.Compact

/-! The local action can be stated one compact test at a time. No common radius for the point limit is assumed. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate ContDiff
variable {κ : ℝ → GoT.Test}
local notation "Field" => Module.End ℂ U.smooth
variable {ι : Type*} [Fintype ι]
def OnTests (φ : ι → GoT.Test → Field) (f : Fin 4 → ι → GoT.Test) : Prop :=
  ∀ i μ, ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ g : GoT.Test, HasCompactSupport g →
    ∀ᶠ R : ℝ in atTop, ∀ (p : 0 < R) (v : U.smooth),
    charge U φ (f μ) p (φ i g v) - φ i g (charge U φ (f μ) p v) = z • φ i (diff μ g) v

theorem common_radius (sp : U.SpectrumIn forwardCone) (heat : Recon.IsHeat κ)
    {φ : ι → GoT.Test → Field} {F : ι → ℝ → Op}
    (a : ∀ i, Recon.Bounded U (φ i)) (b : ∀ i, Recon.Gives U κ (F i) (φ i))
    {f : Fin 4 → ι → GoT.Test} (t : OnTests U φ f)
    {K : Set E4} (c : IsCompact K) :
    ∀ᶠ R : ℝ in atTop, ∀ i μ, ∃ z : ℂ, ‖z‖ = 1 ∧
      ∀ (p : 0 < R) (v : U.smooth) (g : GoT.Test), tsupport g ⊆ K →
        charge U φ (f μ) p (φ i g v) - φ i g (charge U φ (f μ) p v) = z • φ i (diff μ g) v := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro μ
  obtain ⟨z,n,e⟩ := t i μ
  let A := discrepancy U sp heat a b (f μ) i μ z
  have q : ∀ g : GoT.Test, HasCompactSupport g →
      ∀ᶠ R : ℝ in atTop, ∀ p v, A R p v g = 0 := by
    intro g s
    filter_upwards [e g s] with R h p v
    unfold A
    rw [discrepancy_apply,residual,h p v,sub_self,Submodule.coe_zero]
  filter_upwards [uniform_on_compact A q c] with R h
  refine ⟨z,n,fun p v g s => ?_⟩
  have l := h p v g s
  unfold A at l
  rw [discrepancy_apply] at l
  exact sub_eq_zero.mp (show residual U φ (f μ) i μ z p v g = 0 from Subtype.ext l)

theorem compact_action (sp : U.SpectrumIn forwardCone) (heat : Recon.IsHeat κ)
    {φ : ι → GoT.Test → Field} {F : ι → ℝ → Op}
    (a : ∀ i, Recon.Bounded U (φ i)) (b : ∀ i, Recon.Gives U κ (F i) (φ i))
    {f : Fin 4 → ι → GoT.Test} (t : OnTests U φ f) :
    ∃ g : GoT.Test, mass g = 1 ∧ cost g = 1 ∧ Acts U φ f g := by
  obtain ⟨g,m,l,s⟩ := compact_mollifier
  refine ⟨g,m,l,?_⟩
  filter_upwards [common_radius U sp heat a b t (isCompact_closedBall (0:E4) 1)]
    with R h p i μ
  obtain ⟨z,n,e⟩ := h i μ
  exact ⟨z,n,fun j v => e p v _ ((s j).trans Metric.ball_subset_closedBall)⟩

end
end TargetStressTransfer

#print axioms TargetStressTransfer.OnTests
#print axioms TargetStressTransfer.common_radius
#print axioms TargetStressTransfer.compact_action
