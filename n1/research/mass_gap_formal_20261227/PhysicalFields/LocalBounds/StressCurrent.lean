import LocalBounds.StressRelations
/-! The two ordered variations of J and the off-diagonal trace identity.
All four spin indices are free, including the coincident cases. -/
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

def Compose.chargedCurrent (k b i a : Fin 2) : V :=
  M.Q k (M.bar b (M.J i a))

theorem Compose.stress_second (i a b : Fin 2) :
    M.bar a (M.bar b (M.J i a)) = D1.eps a b • (2:ℂ) • M.deriv i a M.X := by
  have h := congrArg (M.bar a) (stress_constraint M i a b)
  rw [map_sub,stress_b_square,sub_zero,map_smul] at h
  have u := M.mixed i a M.X
  rw [stress_chiral,map_zero,add_zero] at u
  rw [h,u]

theorem Compose.stress_right (i k a b : Fin 2) :
    chargedCurrent M k b i a - chargedCurrent M k a i b =
      D1.eps a b • M.Q k (M.Q i M.X) := by
  have h := congrArg (M.Q k) (stress_constraint M i a b)
  rwa [map_sub,map_smul] at h

theorem Compose.stress_left (i k a b : Fin 2) :
    chargedCurrent M k b i a - chargedCurrent M i b k a =
      (2:ℂ) • (M.deriv k b (M.J i a) - M.deriv i b (M.J k a)) -
      D1.eps i k • M.bar b (M.bar a M.Xstar) := by
  have h := congrArg (M.bar b) (stress_conjugate M i k a)
  rw [map_sub,map_smul] at h
  unfold chargedCurrent
  linear_combination (norm := module) M.mixed k b (M.J i a) - M.mixed i b (M.J k a) - h

theorem Compose.stress_diag_right (i a b : Fin 2) :
    chargedCurrent M i b i a = chargedCurrent M i a i b := by
  apply sub_eq_zero.mp
  rw [stress_right,stress_q_square,smul_zero]

theorem Compose.stress_diag_left (i k a : Fin 2) :
    chargedCurrent M k a i a - chargedCurrent M i a k a =
      (2:ℂ) • (M.deriv k a (M.J i a) - M.deriv i a (M.J k a)) := by
  rw [stress_left,stress_b_square,smul_zero,sub_zero]

theorem Compose.stress_cross (i k a b : Fin 2) :
    chargedCurrent M k b i a - chargedCurrent M i a k b =
      M.deriv k b (M.J i a) - M.deriv i b (M.J k a) +
      M.deriv k a (M.J i b) - M.deriv i a (M.J k b) := by
  have hh : M.Q i (M.Q k M.X) + M.Q k (M.Q i M.X) = 0 := M.fields.QQ i k M.X
  linear_combination (norm := module) (1/2:ℂ) •
    (stress_left M i k a b + stress_left M i k b a +
      stress_right M i k a b + stress_right M k i a b +
      D1.eps a b • hh - D1.eps i k • stress_b_pair M a b M.Xstar)

#print axioms XuGap.Compose.stress_second
#print axioms XuGap.Compose.stress_right
#print axioms XuGap.Compose.stress_left
#print axioms XuGap.Compose.stress_diag_right
#print axioms XuGap.Compose.stress_diag_left
#print axioms XuGap.Compose.stress_cross
end XuGap
