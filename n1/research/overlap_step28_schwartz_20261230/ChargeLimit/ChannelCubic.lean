import ChargeLimit.CubeCenter
import ChargeLimit.CubeKernel

/-! The two diagonal spin rotations constrain every cubic coefficient. A spin entry of the tensor can survive only with the output index and a complementary pair. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

open Complex

abbrev Triple := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ

def rotateTriple (D : Mat) (U : Triple) (α i j k : Fin 4) :=
  ∑ p, ∑ q, ∑ t, D p i * D q j * D t k * U α p q t

structure Cubic (U : Triple) : Prop where
  swap₁ : ∀ α i j k, U α i j k = U α j i k
  swap₂ : ∀ α i j k, U α i j k = U α i k j
  move : ∀ r s : Fin 4, r < s → ∀ α i j k,
    rotateTriple (turn r s) U α i j k =
      2 * ∑ t, turn r s α t * U t i j k

variable {U : Triple} {k : Fin 4}

def ea : Fin 4 → Bool := ![true,false,true,false]
def we : Fin 4 → Bool := ![false,true,true,false]
def peer : Fin 4 → Fin 4 := ![1,0,3,2]

def angle (u : Bool) := if u then 1+I else 1-I

lemma diagonal_east : turn 0 1 = diagonal (angle ∘ ea) := by
  rw [turn,east_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [east,angle,ea,sub_eq_add_neg]

lemma diagonal_west : turn 2 3 = diagonal (angle ∘ we) := by
  rw [turn,west_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [west,angle,we,sub_eq_add_neg]

def Two (x i j k : Bool) :=
  (i = x ∧ j ≠ k) ∨ (j = x ∧ i ≠ k) ∨ (k = x ∧ i ≠ j)

lemma angle_test (x i j k : Bool) (h : angle i * angle j * angle k = 2 * angle x) :
    Two x i j k := by
  cases x <;> cases i <;> cases j <;> cases k <;>
    first | unfold Two; decide | norm_num [angle,Complex.ext_iff] at h

lemma diagonal_test (a : Fin 4 → Bool)
    (ht : rotateTriple (diagonal (angle ∘ a)) U α i j k =
      2 * ∑ t, diagonal (angle ∘ a) α t * U t i j k)
    (hu : U α i j k ≠ 0) : Two (a α) (a i) (a j) (a k) := by
  simp [rotateTriple,diagonal_apply,ite_mul,mul_ite] at ht
  exact angle_test _ _ _ _ (mul_right_cancel₀ hu (ht.trans (mul_assoc _ _ _).symm))

end ChargeLimit.Channel
