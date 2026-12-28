import XuGap.PauliDisplacement

/-!
# Lifting a tensor identity from null displacements to every vector
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem cartRead_ext (W Y : SpinSlot → V) (M : Module.End ℂ V) (c : ℂ)
    (A : Momentum ≃ₗ[ℝ] Momentum)
    (h : ∀ u, cartRead Y (A (spinRay u)) = c • M (cartRead W (spinRay u)))
    (w : Momentum) :
    cartRead Y (A w) = c • M (cartRead W w) := by
  have e : w ∈ Submodule.span ℝ (range spinRay) := by rw [ray_span]; exact Submodule.mem_top
  induction e using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    exact h u
  | zero => simp [cartRead]
  | add x y _ _ a b => rw [map_add,cartRead_add,a,b,cartRead_add,map_add,smul_add]
  | smul r x _ a =>
    rw [map_smul,cartRead_scale,a,cartRead_scale,map_smul,smul_comm]

theorem dottedDet_scale (c : ℂ) (u v : WeylPair) :
    dottedDet (c • u) v = c * dottedDet u v ∧
    dottedDet u (c • v) = c * dottedDet u v := by
  simp only [dottedDet,Pi.smul_apply,smul_eq_mul]
  constructor <;> ring

theorem spinSlots_map (M : Module.End ℂ WeylPair) (u : WeylPair) :
    M u = u 0 • M (spinUnit 0) + u 1 • M (spinUnit 1) := by
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  ext i
  fin_cases i <;> simp [spinUnit,Pi.single_apply]

theorem unitSpin.determinant {M : Module.End ℂ WeylPair} (h : unitSpin M)
    (u v : WeylPair) : dottedDet (M u) (M v) = dottedDet u v := by
  rw [spinSlots_map M u,spinSlots_map M v]
  simp only [dottedDet,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  unfold unitSpin at h
  linear_combination (u 0 * v 1 - u 1 * v 0) * h

theorem unitSpin.dotted {M : Module.End ℂ WeylPair} (h : unitSpin M)
    (u v : WeylPair) : dottedDet (dottedMap M u) (dottedMap M v) = dottedDet u v := by
  simpa [dottedMap,dottedDet] using congrArg conj (h.determinant (conj u) (conj v))

#print axioms XuGap.cartRead_ext
#print axioms XuGap.dottedDet_scale
#print axioms XuGap.spinSlots_map
#print axioms XuGap.unitSpin.determinant
#print axioms XuGap.unitSpin.dotted

end XuGap
