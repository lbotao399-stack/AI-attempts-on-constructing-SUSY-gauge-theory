import TargetStressTransfer.Common
import TargetStressTransfer.TestTopology
import TargetStressTransfer.Category

/-! A continuous map on the original Schwartz space measures the discrepancy of the two ordered insertions on a vector. -/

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
def residual (φ : ι → GoT.Test → Field) (f : ι → GoT.Test)
    (i : ι) (μ : Fin 4) (z : ℂ) {R : ℝ} (p : 0 < R) (v : U.smooth)
    (g : GoT.Test) : U.smooth :=
  charge U φ f p (φ i g v) - φ i g (charge U φ f p v) - z • φ i (diff μ g) v

def discrepancy (sp : U.SpectrumIn forwardCone) (heat : Recon.IsHeat κ)
    {φ : ι → GoT.Test → Field} {F : ι → ℝ → Op}
    (a : ∀ i, Recon.Bounded U (φ i)) (b : ∀ i, Recon.Gives U κ (F i) (φ i))
    (f : ι → GoT.Test) (i : ι) (μ : Fin 4) (z : ℂ)
    (R : ℝ) (p : 0 < R) (v : U.smooth) : GoT.Test →L[ℂ] H :=
  let Ψ := linear U sp heat (a i) (b i)
  let h : Recon.Bounded U Ψ := a i
  (∑ j, pairField U (a j) h (spread (f j) p) v) -
    evalField U h (charge U φ f p v) - z • ((evalField U h v).comp (directional μ))

theorem discrepancy_apply (sp : U.SpectrumIn forwardCone) (heat : Recon.IsHeat κ)
    {φ : ι → GoT.Test → Field} {F : ι → ℝ → Op}
    (a : ∀ i, Recon.Bounded U (φ i)) (b : ∀ i, Recon.Gives U κ (F i) (φ i))
    (f : ι → GoT.Test) (i : ι) (μ : Fin 4) (z : ℂ)
    (R : ℝ) (p : 0 < R) (v : U.smooth) (g : GoT.Test) :
    discrepancy U sp heat a b f i μ z R p v g =
      (residual U φ f i μ z p v g : H) := by
  simp only [discrepancy,sub_apply,sum_apply,
    smul_apply,ContinuousLinearMap.comp_apply,directional_apply,
    residual,charge,LinearMap.sum_apply,Submodule.coe_sub,Submodule.coe_sum,
    Submodule.coe_smul_of_tower]
  rfl

end
end TargetStressTransfer

#print axioms TargetStressTransfer.residual
#print axioms TargetStressTransfer.discrepancy
#print axioms TargetStressTransfer.discrepancy_apply
