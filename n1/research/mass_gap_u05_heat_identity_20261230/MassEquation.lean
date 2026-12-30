import ThermalWords.SoftKernel

/-! The rescaled full field satisfies the massive Gaussian equation with the ordinary linear mass interpolation. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)
open XuGap.ActualU2SpinReality
variable {H : Op n}
variable [NeZero n] [CompleteSpace A]
variable {V K : A} {u : ℝ} {R : Op n}
variable {r : ℂ} {m : ℝ} {S : Op n}

def withMass (S : Op n) (m : ℝ) := (m:ℂ) • (1:Op n) + ((1-m:ℝ):ℂ) • S

omit [NeZero n] [CompleteSpace A] in
theorem massive_columns (e : (fun i => surplus F i * K) = rows S (fullColumn F K))
    (m : ℝ) (i : Slot n) :
    (surplus F i + m • col F false i) * K = rows (withMass S m) (fullColumn F K) i := by
  rw [withMass,rows_add,rows_scale,rows_scale,← e,rows_one]
  simp only [Pi.add_apply,Pi.smul_apply,fullColumn,surplus,add_mul,sub_mul,smul_mul_assoc,
    Complex.ofReal_sub,Complex.ofReal_one,← Complex.coe_smul]
  module

theorem mass_equation (h : Filled F occupation) (hr : r ≠ 0) (hm : r^2 = 1-(m:ℂ))
    (e : (fun i => surplus F i * K) = rows S (fullColumn F K)) :
    Equation F (withMass S m) r (flow (insertion F) m * K) := by
  have t : (fun j => mixed F r j * (flow (insertion F) m * K)) =
      r⁻¹ • (fun j => flow (insertion F) m * fullColumn F K j) := by
    funext j
    rw [← mul_assoc,move_mixed F h hr hm,smul_mul_assoc,mul_assoc]
    rfl
  unfold Equation
  rw [t,scale_rows,rows_prefix]
  funext i
  rw [smul_mul_assoc,← mul_assoc,move_Y F h,mul_assoc,massive_columns F e]
  rfl

def loaded (F : Fermions (Slot n) A) (V : A) (H : Op n) (u m : ℝ) :=
  flow (insertion F) m * seed F V H u

theorem loaded_equation (h : Filled F occupation) (hr : r ≠ 0) (hm : r^2 = 1-(m:ℂ))
    (j : Hᵀ * J = J * H) (v : BaseState F V) (p : Logistic H u R) :
    Equation F (withMass (soft R) m) r (loaded F V H u m) :=
  mass_equation F h hr hm (quiet_rows F (returned F h j v p))

#print axioms ThermalWords.withMass
#print axioms ThermalWords.massive_columns
#print axioms ThermalWords.mass_equation
#print axioms ThermalWords.loaded
#print axioms ThermalWords.loaded_equation

end ThermalWords
end
