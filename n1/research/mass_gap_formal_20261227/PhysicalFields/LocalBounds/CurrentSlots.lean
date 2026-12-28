import LocalBounds.AdjointCartesian
/-! Actual field labels for the lower stress and upper axial current.
The trace recovery is performed before selecting either label. -/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5000

variable {H V τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D} [AddCommGroup V] [Module ℂ V]
    (M : PointMultiplet S V τ)


def Compose.stressSlot (κ : ℝ) (i j : Fin 4) : V :=
  StressTrace.recover (D1.cart2 (D1.fzTensor M κ 0)) i j

def Compose.axialSlot (j : Fin 4) : V :=
  (Hook.sg j : ℂ) • D1.cart (D1.J M) j

theorem Compose.stress_slot_real (κ : ℝ) (f : τ) (i j : Fin 4) :
    CoreAdjoint (M.smear f false (stressSlot M κ i j))
      (M.smear f false (stressSlot M κ i j)) := by
  have r := stress_cart_real M κ f
  have t := (((r 0 0).sub (r 1 1)).sub (r 2 2)).sub (r 3 3)
  simp only [stressSlot,StressTrace.recover,StressTrace.trace,map_smul,map_sub]
  simpa only [Complex.conj_ofReal] using (r i j).sub (pair_scale t (Hook.g i j))

theorem Compose.axial_slot_real (f : τ) (j : Fin 4) :
    CoreAdjoint (M.smear f false (axialSlot M j)) (M.smear f false (axialSlot M j)) := by
  simp only [axialSlot,map_smul]
  simpa only [Complex.conj_ofReal] using pair_scale (axial_cart_real M f j) (Hook.sg j)

theorem Compose.stress_slot_measure (κ : ℝ) (f : τ) (i j : Fin 4) :
    D1.tested M f (D1.cart2 (D1.fzTensor M κ 0) i j) =
      StressTrace.mixed (fun a b => M.smear f false (stressSlot M κ a b)) i j := by
  let S₀ := D1.cart2 (D1.fzTensor M κ 0)
  have zero : M.smear f true (S₀ i j) = 0 := by
    simp [S₀,D1.cart2,Cartesian.map_cart,D1.fzTensor,D1.mixedCurrent,D1.J,M.hQ,M.hbar,M.hJ]
    simp [D1.cart]
  have eq : StressTrace.mixed (stressSlot M κ) i j = S₀ i j :=
    congrFun (congrFun (StressTrace.mixed_recover S₀) i) j
  change D1.tested M f (S₀ i j) = _
  rw [D1.tested,zero,add_zero]
  simpa only [StressTrace.mixed,StressTrace.trace,map_smul,map_sub] using
    congrArg (M.smear f false) eq.symm

theorem Compose.axial_slot_measure (f : τ) (j : Fin 4) :
    D1.tested M f (D1.cart (D1.J M) j) = Hook.sg j • M.smear f false (axialSlot M j) := by
  have zero : M.smear f true (D1.cart (D1.J M) j) = 0 := by
    rw [Cartesian.map_cart]
    simp [D1.J,M.hJ,D1.cart]
  rw [D1.tested,zero,add_zero,axialSlot,map_smul]
  have e : Hook.sg j * Hook.sg j = 1 := by unfold Hook.sg; split <;> norm_num
  apply LinearMap.ext
  intro u
  rw [LinearMap.smul_apply,LinearMap.smul_apply,Cartesian.real_scale,smul_smul,e,one_smul]

#print axioms XuGap.Compose.stress_slot_real
#print axioms XuGap.Compose.axial_slot_real
#print axioms XuGap.Compose.stress_slot_measure
#print axioms XuGap.Compose.axial_slot_measure
end XuGap
