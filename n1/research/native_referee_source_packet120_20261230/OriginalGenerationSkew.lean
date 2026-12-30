import Mathlib.Data.Fin.Basic
namespace OriginalGenerationSkew
def d (a b : Fin 4) : Int := if a=b then 1 else 0
def E (i j a b : Fin 4) : Int := d i a * d j b
def K (i j a b : Fin 4) : Int := E i j a b - E j i a b
def s4 (f : Fin 4→Int) := f 0+f 1+f 2+f 3
def mul (A B : Fin 4→Fin 4→Int) (a b : Fin 4) :=
  s4 (fun k => A a k * B k b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_offdiag_product (i j k a b : Fin 4)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    mul (K i j) (K j k) a b = E i k a b := by
  have h : ∀ i j k a b : Fin 4, i≠j → i≠k → j≠k →
      mul (K i j) (K j k) a b = E i k a b := by decide
  exact h i j k a b hij hik hjk

set_option maxRecDepth 100000 in
theorem actual_square_product (i j a b : Fin 4) (hij : i≠j) :
    mul (K i j) (K i j) a b = -E i i a b - E j j a b := by
  have h : ∀ i j a b : Fin 4, i≠j →
      mul (K i j) (K i j) a b = -E i i a b - E j j a b := by decide
  exact h i j a b hij

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_diagonal_product (i j k a b : Fin 4)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    -(mul (K i j) (K i j) a b + mul (K i k) (K i k) a b -
      mul (K j k) (K j k) a b) = 2*E i i a b := by
  have h : ∀ i j k a b : Fin 4, i≠j → i≠k → j≠k →
      -(mul (K i j) (K i j) a b + mul (K i k) (K i k) a b -
        mul (K j k) (K j k) a b) = 2*E i i a b := by decide
  exact h i j k a b hij hik hjk

/-- Fixed invertible skew matrix B=K01+K23; exact square -I. -/
def B (a b : Fin 4) := K 0 1 a b + K 2 3 a b
set_option maxRecDepth 100000 in
theorem actual_B_inv (a b : Fin 4) : mul B B a b = -d a b := by
  have h : ∀ a b : Fin 4, mul B B a b = -d a b := by decide
  exact h a b
#print axioms actual_offdiag_product
#print axioms actual_square_product
#print axioms actual_diagonal_product
#print axioms actual_B_inv
end OriginalGenerationSkew
