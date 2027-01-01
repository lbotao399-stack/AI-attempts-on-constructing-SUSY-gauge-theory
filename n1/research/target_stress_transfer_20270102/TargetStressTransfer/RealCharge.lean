import TargetStressTransfer.Product

/-! Assemble the original finite list of smeared field operators and its coherent sharp-window representatives on one common domain. -/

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
def charge (φ : ι → GoT.Test → Field) (f : ι → GoT.Test) {R : ℝ} (p : 0 < R) : Field :=
  ∑ i, φ i (spread (f i) p)

theorem charge_graph (sp : U.SpectrumIn forwardCone)
    {φ : ι → GoT.Test → Field} (b : ∀ i, Recon.Bounded U (φ i))
    (f : ι → GoT.Test) {R : ℝ} (p : 0 < R) :
    Through U sp (charge U φ f p) := by
  intro v
  simp only [charge, LinearMap.sum_apply,Submodule.coe_sum]
  exact tendsto_finsetSum _ (fun i _ => graph U sp (b i) _ v)

theorem charge_native (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {φ : ι → GoT.Test → Field} {F : ι → ℝ → Op} (h : ∀ i, Recon.Gives U κ (F i) (φ i))
    (f : ι → GoT.Test) {R : ℝ} (p : 0 < R) :
    Realizes U sp (profile U (fun i => slice U (F i)) f p) (charge U φ f p) := by
  intro E q v
  simp only [profile, sum_apply, charge, LinearMap.sum_apply,
    Submodule.coe_sum,map_sum]
  exact Finset.sum_congr rfl (fun i _ => native U sp g (h i) _ E q v)

end
end TargetStressTransfer

#print axioms TargetStressTransfer.charge
#print axioms TargetStressTransfer.charge_graph
#print axioms TargetStressTransfer.charge_native
