import XuGap.CloverColor

/-!
# Both microscopic physical rows transform by the actual color rotation

The curvature and current have the same law for every external
spin component. There is no change to the charge or normalization.
-/

noncomputable section
open Matrix
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01

variable {n : ℕ}

theorem originalRotation_apply (G : Site n → SU2) (f : Slot n → ℂ) (a : Slot n) :
    (originalRotation G *ᵥ f) a = ∑ b : Fin 3,
      (ActualFiniteSU2OverlapU01.adjColor (G a.1) a.2.2 b : ℂ) * f (a.1,a.2.1,b) := by
  rw [mulVec,dotProduct,Fintype.sum_prod_type]
  simp only [originalRotation]
  rw [Finset.sum_eq_single a.1]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single a.2.1]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    simp
  · intro x _ hx
    simp [Ne.symm hx]
  simp

variable [NeZero n]

theorem originalChange_trace (G : Site n → SU2) (U : Config n) (x : Site n) (α : Fin 4) :
    curvatureTraceRow (originalChange G U) x α =
      originalRotation G *ᵥ curvatureTraceRow U x α := by
  funext a
  rw [originalRotation_apply]
  by_cases h : a.1 = x
  · simp only [curvatureTraceRow,h,if_true,originalChange_spin,Matrix.sum_apply,smul_apply,
      smul_eq_mul]
  simp [curvatureTraceRow,h]

theorem originalChange_current (G : Site n → SU2) (U : Config n) (x : Site n) (μ α : Fin 4) :
    supercurrentRow (originalChange G U) x μ α =
      originalRotation G *ᵥ supercurrentRow U x μ α := by
  funext a
  rw [originalRotation_apply]
  by_cases h : a.1 = x
  · simp only [supercurrentRow,h,if_true,originalChange_spin,Finset.sum_mul,Matrix.smul_mul,
      Matrix.sum_apply,smul_apply,smul_eq_mul]
  simp [supercurrentRow,h]

theorem originalChange_equation (r : ActualU1FiniteRegulator)
    (G : Site r.geometry.n → SU2) (U : r.gaugeConfig)
    (h : originalActive r U) (f : r.slots → ℂ) :
    r.physicalEquationRow (originalChange G U) (originalRotation G *ᵥ f) =
      originalRotation G *ᵥ r.physicalEquationRow U f := by
  have hd : (originalRotation G)ᵀ * r.actualD (originalChange G U) =
      r.actualD U * (originalRotation G)ᵀ := by
    have he := congrArg (fun A => (originalRotation G)ᵀ * A * (originalRotation G)ᵀ)
      (originalChange_dirac G h)
    dsimp only at he
    rw [← Matrix.mul_assoc _ (originalRotation G) _,originalRotation_orthogonal,one_mul,
      Matrix.mul_assoc _ (r.actualD (originalChange G U) * originalRotation G) _,
      Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp (originalRotation_orthogonal G),mul_one] at he
    exact he
  let c := ((r.spacing * Real.sqrt r.spacing:ℝ):ℂ)
  change c • ((originalRotation G *ᵥ f) ᵥ* r.actualD (originalChange G U)) =
    originalRotation G *ᵥ (c • (f ᵥ* r.actualD U))
  rw [← vecMul_transpose,vecMul_vecMul,hd,← vecMul_vecMul,vecMul_transpose,mulVec_smul]

end XuGap

#print axioms XuGap.originalRotation_apply
#print axioms XuGap.originalChange_trace
#print axioms XuGap.originalChange_current
#print axioms XuGap.originalChange_equation
