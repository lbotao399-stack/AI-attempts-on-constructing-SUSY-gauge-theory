import XuGap.HookAction

/-!
# Every component follows by taking the quotient by the two shell bounds
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} {τ : Type*}
    {F : PointMultiplet G V τ} {T : SpinStress V} {κ : ℝ} {l : ℂ}

theorem hookProject_of_reads (B : Tensor3 V) (L : V →ₗ[ℂ] W)
    (h : ∀ i z, L (hookRead (hookProject B) i z) = 0)
    (g : ∀ i z, L (hookRead (hookFlip (hookProject B)) i z) = 0)
    (x y z : SpinSlot) : L (hookProject B x y z) = 0 := by
  have a : ∀ i z, hookRead (tensorMap L B) i z = 0 := by
    intro i z
    rw [← hookRead_map,← hookRead_project]
    exact h i z
  have b : ∀ i z, hookRead (hookFlip (tensorMap L B)) i z = 0 := by
    intro i z
    change hookRead (tensorMap L (hookFlip B)) i z = 0
    rw [← hookRead_map,← hookRead_project,← hookProject_flip]
    exact g i z
  change tensorMap L (hookProject B) x y z = 0
  rw [hookProject_map,hookProject_zero _ a b]
  rfl

theorem StressPair.detects (h : StressPair F T κ) (hl : l = Complex.I ∨ l = -Complex.I)
    (L : V →ₗ[ℂ] W)
    (a : ∀ i z, L (F.Q i (F.rightHook.currentCurl z)) = 0)
    (b : ∀ i z, L (F.bar i (F.leftHook.currentCurl z)) = 0)
    (x y z : SpinSlot) : L (F.tensor T κ l x y z) = 0 := by
  have hn := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h.nonzero)
  apply hookProject_of_reads (F.rawTensor T κ l) L _ _ x y z
  · intro i z
    have t := a i z
    rw [(h.components hl i z).1,map_smul] at t
    exact (smul_eq_zero.mp t).resolve_left hn
  · intro i z
    have t := b i z
    rw [(h.components hl i z).2,map_smul] at t
    exact (smul_eq_zero.mp t).resolve_left (neg_ne_zero.mpr hn)

#print axioms XuGap.hookProject_of_reads
#print axioms XuGap.StressPair.detects

end XuGap
