import Recon.Proof.TableTools

/-!
# The node `Indep`: `Z₀`, `Z₁` are not zero, and `A`, `B` are independent

The numbers `T00`, `T03` evaluate the polynomials of two letters at two points.
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-- **Independence of the special fields.** -/
theorem indep : Indep := by
  refine ⟨fun h e => ?_, fun x y e => ?_⟩
  · have a : Tab.T00 1 2 (Tab.tw 0 0 (μ h) (μ h ^ 2 * μb 1)) = 0 := (congrArg _ e).trans (map_zero _)
    rw [Tab.T00_tw] at a
    simp at a
    norm_num at a
  · have a (s t : ℂ) : x * (s * t) + y * s ^ 2 = 0 := by
      have := (congrArg (Tab.T03 (Sum.elim ![s, 1] 1) (Sum.elim ![t, 1] 1)) e).trans (map_zero _)
      rw [map_add, map_smul, map_smul] at this
      have h₁ := Tab.T03_tw (μ 0) (μ 0 * μb 1 ^ 3) (Sum.elim ![s, 1] 1) (Sum.elim ![t, 1] 1)
      have h₂ := Tab.T03_tw (μ 0 ^ 2 * μb 1) (μb 1 ^ 2) (Sum.elim ![s, 1] 1) (Sum.elim ![t, 1] 1)
      rw [show sA = Tab.tw 0 3 (μ 0) (μ 0 * μb 1 ^ 3) from rfl, show sB = Tab.tw 0 3 (μ 0 ^ 2 * μb 1) (μb 1 ^ 2) from rfl, h₁, h₂] at this
      simpa using this
    have h₀ : y = 0 := by simpa using a 1 0
    exact ⟨by simpa [h₀] using a 1 1, h₀⟩

example : Indep := indep
end Recon.Free
#print axioms Recon.Free.indep
