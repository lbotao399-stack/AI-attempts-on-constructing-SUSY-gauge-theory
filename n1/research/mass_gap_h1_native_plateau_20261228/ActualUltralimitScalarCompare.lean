import XuGap.ActualFiniteBandUltralimit
noncomputable section
open Filter Topology
namespace XuGap
section NativeScalarCompare
theorem actualUltraLimit_sub_bound (U : Ultrafilter ℕ) (f g : ℕ → ℂ)
    (hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C) (hg : ∃ C : ℝ, ∀ i, ‖g i‖ ≤ C)
    (δ : ℝ) (h : ∀ᶠ i in (U : Filter ℕ), ‖f i-g i‖ ≤ δ) :
    ‖actualUltraLimit U f-actualUltraLimit U g‖ ≤ δ :=
  le_of_tendsto ((actualUltraLimit_tendsto U f hf).sub
    (actualUltraLimit_tendsto U g hg)).norm h

theorem actualUltraLimit_add_bound (U : Ultrafilter ℕ) (f g : ℕ → ℂ)
    (hf : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C) (hg : ∃ C : ℝ, ∀ i, ‖g i‖ ≤ C)
    (δ : ℝ) (h : ∀ᶠ i in (U : Filter ℕ), ‖f i+g i‖ ≤ δ) :
    ‖actualUltraLimit U f+actualUltraLimit U g‖ ≤ δ :=
  le_of_tendsto ((actualUltraLimit_tendsto U f hf).add
    (actualUltraLimit_tendsto U g hg)).norm h
#print axioms XuGap.actualUltraLimit_sub_bound
#print axioms XuGap.actualUltraLimit_add_bound
end NativeScalarCompare
end XuGap
