import LocalBounds.PureColumn
/-! Divided powers of the right lowering operator in the original
field space. Their two neighboring coefficient identities will
realize the symmetric tensor action. -/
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

def Compose.dividedSlot (poly : tensorOrbits A) (x : V) (j : ℕ) : V :=
  ((j.factorial:ℂ)⁻¹) • (rightF poly ^ j) x

theorem Compose.divided_zero (x : V) : dividedSlot poly x 0 = x := by
  simp [dividedSlot]

theorem Compose.divided_raise (h : rightH poly x = (n:ℂ) • x)
    (top : rightE poly x = 0) (j : ℕ) :
    rightE poly (dividedSlot poly x (j+1)) = ((n:ℂ)-j) • dividedSlot poly x j := by
  have hj : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [dividedSlot,map_smul,ladder_step poly h top,dividedSlot,smul_smul,smul_smul,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_inv]
  congr 1
  rw [mul_mul_mul_comm,inv_mul_cancel₀ hj,one_mul,mul_comm]

theorem Compose.divided_lower (x : V) (j : ℕ) :
    rightF poly (dividedSlot poly x j) = ((j:ℂ)+1) • dividedSlot poly x (j+1) := by
  have hj : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [dividedSlot,map_smul,dividedSlot,pow_succ',Module.End.mul_apply,smul_smul,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_inv,← mul_assoc,mul_inv_cancel₀ hj,one_mul]

theorem Compose.divided_bottom (h : rightH poly x = (n:ℂ) • x)
    (top : rightE poly x = 0) : rightF poly (dividedSlot poly x n) = 0 := by
  rw [divided_lower,dividedSlot,ladder_last poly h top,smul_zero,smul_zero]

def Compose.undottedFixed (poly : tensorOrbits A) : Submodule ℂ V :=
  LinearMap.ker (rightE (flip_orbit poly)) ⊓ LinearMap.ker (rightF (flip_orbit poly))

theorem Compose.fixed_power (p : dottedTangent P X) (h : x ∈ undottedFixed poly) (j : ℕ) :
    (dottedGenerator poly p ^ j) x ∈ undottedFixed poly := by
  have e : rightE (flip_orbit poly) x = 0 := h.1
  have f : rightF (flip_orbit poly) x = 0 := h.2
  constructor
  · change rightE (flip_orbit poly) ((dottedGenerator poly p ^ j) x) = 0
    rw [intertwine_powers (fun y => (commute_left_e poly p y).symm),e,map_zero]
  · change rightF (flip_orbit poly) ((dottedGenerator poly p ^ j) x) = 0
    rw [intertwine_powers (fun y => (commute_left_f poly p y).symm),f,map_zero]

theorem Compose.divided_fixed (h : x ∈ undottedFixed poly) (j : ℕ) :
    dividedSlot poly x j ∈ undottedFixed poly :=
  (undottedFixed poly).smul_mem _ (fixed_power poly curve_f_tangent h j)

#print axioms XuGap.Compose.divided_zero
#print axioms XuGap.Compose.divided_raise
#print axioms XuGap.Compose.divided_lower
#print axioms XuGap.Compose.divided_bottom
#print axioms XuGap.Compose.fixed_power
#print axioms XuGap.Compose.divided_fixed
end XuGap
