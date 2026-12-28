import LocalBounds.DividedSlots
import LocalBounds.SlotJet
/-! The divided-power polynomial intertwines the whole Lorentz
spin group. The adjacent terms agree after shifting the index,
including the two endpoint terms. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {x y : V} {r : SL2} {P Q : ℂ → SL2} {X Y : Mat2}

variable (poly : tensorOrbits A) {n : ℕ}

def Compose.slotPolynomial (poly : tensorOrbits A) (n : ℕ) (x : V) : slotArray n →ₗ[ℂ] V where
  toFun a := ∑ j : Fin (n+1), a (0,j) • dividedSlot poly x j.val
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.smul_sum,mul_smul]

theorem Compose.polynomial_power (n : ℕ) (x : V) (z : Z) :
    slotPolynomial poly n x (slotPower n z) =
      ∑ j : Fin (n+1), spinMonomial n j.val z • dividedSlot poly x j.val := rfl

theorem Compose.upper_sum (h : rightH poly x = (n:ℂ) • x) (top : rightE poly x = 0) (z : Z) :
    ∑ j : Fin (n+1), (((n:ℂ)-j.val) * spinMonomial n (j.val+1) z) • dividedSlot poly x j.val =
      rightE poly (∑ j : Fin (n+1), spinMonomial n j.val z • dividedSlot poly x j.val) := by
  rw [map_sum]
  conv_lhs => rw [Fin.sum_univ_castSucc]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.val_last,Fin.val_zero,Fin.val_succ,Fin.coe_castSucc,sub_self,zero_mul,
    zero_smul,add_zero,map_smul,divided_zero,top,smul_zero,zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [divided_raise poly h top,mul_comm,mul_smul]

theorem Compose.lower_sum (h : rightH poly x = (n:ℂ) • x) (top : rightE poly x = 0) (z : Z) :
    ∑ j : Fin (n+1), ((j.val:ℂ) * spinMonomial n (j.val-1) z) • dividedSlot poly x j.val =
      rightF poly (∑ j : Fin (n+1), spinMonomial n j.val z • dividedSlot poly x j.val) := by
  rw [map_sum]
  conv_lhs => rw [Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last,Fin.val_zero,Fin.val_succ,Fin.coe_castSucc,Nat.cast_zero,zero_mul,
    zero_smul,zero_add,map_smul,divided_bottom poly h top,smul_zero,add_zero,
    Nat.add_sub_cancel,Nat.cast_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [divided_lower,mul_comm,mul_smul]

theorem Compose.polynomial_tensor (h : rightH poly x = (n:ℂ) • x) (top : rightE poly x = 0)
    (fixed : x ∈ undottedFixed poly) : slotTensor A (slotPolynomial poly n x) := by
  intro r z
  refine unipotent_pair (fun w => slotPolynomial poly n x (slotPower n w)) ?_ ?_ r z
  · intro u w
    exact integrate_coefficients poly curve_e_tangent curve_e_add flip_e
      (fun j : Fin (n+1) => spinMonomial n j.val) (fun j => dividedSlot poly x j.val)
      (fun j z => ((n:ℂ)-j.val) * spinMonomial n (j.val+1) z)
      (fun i => upper_monomial (Nat.le_of_lt_succ i.isLt))
      (fun i => (divided_fixed poly fixed i.val).1) (upper_sum poly h top) u w
  · intro u w
    exact integrate_coefficients poly curve_f_tangent curve_f_add flip_f
      (fun j : Fin (n+1) => spinMonomial n j.val) (fun j => dividedSlot poly x j.val)
      (fun j z => (j.val:ℂ) * spinMonomial n (j.val-1) z)
      (fun i => lower_monomial (Nat.le_of_lt_succ i.isLt))
      (fun i => (divided_fixed poly fixed i.val).2) (lower_sum poly h top) u w

#print axioms XuGap.Compose.polynomial_power
#print axioms XuGap.Compose.upper_sum
#print axioms XuGap.Compose.lower_sum
#print axioms XuGap.Compose.polynomial_tensor
end XuGap
