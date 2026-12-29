import XuGap.Sprint01HaarSource
import XuGap.Sprint01ShiftedRatio

/-!
# Fixed-fit phase correction and the shifted Ward deficit

W is the five-coordinate read at the same massless parameters. D is its
bare reconstruction. No derivative of W, D or the direction is taken.
-/
noncomputable section
namespace XuGap.Sprint01
open Finset

abbrev Five := Fin 5 → ℂ

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def delta (W : V →ₗ[ℂ] Five) (D : Five →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  LinearMap.id - D.comp W

def fixRow (bad q : V) : V := bad - (2:ℂ) • q

theorem fixedDirection (W : V →ₗ[ℂ] Five) (D : Five →ₗ[ℂ] V)
    (E₁ bad q : V) (k₁ k₂ : ℂ) :
    delta W D (k₁ • E₁ + k₂ • fixRow bad q) =
      delta W D (k₁ • E₁ + k₂ • bad) - (2*k₂) • delta W D q := by
  rw [fixRow, smul_sub, smul_smul, mul_comm k₂, ← add_sub_assoc, map_sub, map_smul]

theorem oldBoundary (W : V →ₗ[ℂ] Five) (E₁ bad q : V) (k₁ k₂ : ℂ)
    (old : W (k₁ • E₁ + k₂ • bad) 4 = 0) :
    W (k₁ • E₁ + k₂ • fixRow bad q) 4 = -2*k₂*W q 4 := by
  rw [fixRow, smul_sub, smul_smul, ← add_sub_assoc, map_sub, map_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, old]
  ring

theorem repairedDirection (W : V →ₗ[ℂ] Five) (E₁ bad q : V) (z : ℂ) :
    W ((z * W (fixRow bad q) 4) • E₁ + (-z * W E₁ 4) • fixRow bad q) 4 = 0 := by
  rw [map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Difference in k₂ C_opp - R_Δ, excluding the separately computed x₃
boundary and profile change. M reads the whole marked discrepancy. -/
theorem residualChange (W : V →ₗ[ℂ] Five) (D : Five →ₗ[ℂ] V)
    (M U : V →ₗ[ℂ] ℂ) (E₁ bad q : V) (k₁ k₂ R : ℂ) :
    (k₂ * (-2 * U q + R) - M (delta W D (k₁ • E₁ + k₂ • fixRow bad q))) -
      (k₂ * (2 * U q + R) - M (delta W D (k₁ • E₁ + k₂ • bad))) =
    -4*k₂*U q + 2*k₂*M (delta W D q) := by
  rw [fixedDirection, map_sub, map_smul, smul_eq_mul]
  ring

/-- Fixed-massless branch, in common units with both odd factors restored.
x₃ times its own marked read is displayed even when it is nonzero. -/
structure Branch where
  k₁ : ℂ
  k₂ : ℂ
  u₁ : ℂ
  u₂ : ℂ
  c : ℂ
  ds : ℂ
  dt : ℂ
  far₁ : ℂ
  prof : ℂ
  x₃ : ℂ
  third : ℂ

namespace Branch
variable (b : Branch)

def discrepancy (e₁ e₂ : ℂ) :=
  b.k₁*e₁ + b.k₂*e₂ - (b.u₁*b.ds + b.u₂*b.dt + b.prof + b.x₃*b.third)

def defect (A opp far₂ Δ : ℂ) :=
  (2*(b.u₁-b.k₁)*b.c + b.k₁*b.far₁ + b.k₂*(opp+far₂) - Δ - b.prof -
    b.x₃*b.third + (b.u₁*A-b.u₂)*b.dt) / b.u₁

theorem sourceDefect {r : XuGap.ActualU1FiniteRegulator} (a : Source r)
    (hf : a.FiniteReads) (h₀ : a.integralJet 1 = 0)
    (h₁ : HasDerivAt a.integralJet 0 1) (hu : b.u₁ ≠ 0) (A : ℂ) :
    let x := a.read false
    let dx := a.read true
    let Δ := b.discrepancy (-2*b.c+b.far₁) dx.active
    b.ds + A*b.dt + 2*b.c =
      b.defect A x.opposite (x.S - dx.S) Δ := by
  have h := (a.selectedWard hf h₀ h₁).1
  dsimp only [defect, discrepancy, Rows.opposite, Rows.active]
  rw [eq_div_iff hu, h]
  ring

end Branch

/-- The chiral sum is taken before dividing by the physical c₂.
No equality of the two branch directions is required. -/
theorem combinedSlope {J : Type} [Fintype J] (b : J → Branch) (res : J → ℂ)
    (c t s ds dt : ℝ) (hc : c ≠ 0) (ht : t ≠ 0)
    (χ : ∑ j, (b j).c = (c:ℂ)) (S : ∑ j, (b j).ds = (ds:ℂ))
    (T : ∑ j, (b j).dt = (dt:ℂ))
    (h : ∀ j, (b j).ds + ((-s/t:ℝ):ℂ)*(b j).dt + 2*(b j).c = res j) :
    ((ratioSlope c t s ds dt - 2 : ℝ) : ℂ) = -(∑ j, res j)/(c:ℂ) := by
  rw [slopeDefect _ _ _ _ _ hc ht]
  simp_rw [← h]
  rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, χ, S, T]
  push_cast
  rfl

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.delta
#print axioms XuGap.Sprint01.fixRow
#print axioms XuGap.Sprint01.fixedDirection
#print axioms XuGap.Sprint01.oldBoundary
#print axioms XuGap.Sprint01.repairedDirection
#print axioms XuGap.Sprint01.residualChange
#print axioms XuGap.Sprint01.Branch
#print axioms XuGap.Sprint01.Branch.discrepancy
#print axioms XuGap.Sprint01.Branch.defect
#print axioms XuGap.Sprint01.Branch.sourceDefect
#print axioms XuGap.Sprint01.combinedSlope
