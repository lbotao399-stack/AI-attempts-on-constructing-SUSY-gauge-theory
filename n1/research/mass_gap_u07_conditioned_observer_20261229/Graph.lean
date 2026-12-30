import PairObserver.Equation
import PairObserver.Catalog
import PairObserver.Circle

/-! Every vector in the occupied constraint space is priced with the same scalar. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset Matrix VacuumRank
open scoped Matrix.L2OpNorm
variable {L ι : Type} [DecidableEq L] [Fintype ι] [DecidableEq ι]
  {K : Matrix ι ι ℂ} {p : Finset L → ℝ} {R m : ℝ}
  {D P : Matrix ι ι ℂ} {d q : ℝ}
variable (C : Catalog K p m R)


theorem Catalog.graph (I : Finset L) (hi : 0 < p I)
    (h : D + Dᴴ = (2:ℂ) • (D * Dᴴ))
    (c : P * K = 1 - D) (e : P = D + (m:ℂ) • (1-D)) (hp : IsUnit P)
    (x y : vec ι) (eq : constrained D P (C.U I) x y) :
    ‖act D x‖ ≤ C.price I * ‖y‖ := by
  obtain ⟨s⟩ := C.old I hi
  have a := (eliminate s.left s.right c hp).mp eq
  rw [← a, ← compose]
  have g := C.kinetic I D (native_price h (e ▸ c) C.mirror)
  exact (acting _ _).trans (mul_le_mul_of_nonneg_right g (norm_nonneg _))

theorem Catalog.uniform (I : Finset L) (hi : 0 < p I)
    (h : D + Dᴴ = (2:ℂ) • (D * Dᴴ))
    (c : P * K = 1 - D) (e : P = D + (m:ℂ) • (1-D)) (hp : IsUnit P)
    (ht : C.price I ≤ d) (x y : vec ι) (eq : constrained D P (C.U I) x y) :
    ‖act D x‖^2 ≤ d^2 * ‖y‖^2 := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ((C.graph I hi h c e hp x y eq).trans ?_) 2
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

def graphLow (D P : Matrix ι ι ℂ) (I : Finset L) (q : ℝ) (x : vec ι) :=
  ∃ y : vec ι, constrained D P (C.U I) x y ∧ ‖y‖^2 ≤ q * ‖x‖^2

theorem Catalog.energy (I : Finset L) (hi : 0 < p I)
    (h : D + Dᴴ = (2:ℂ) • (D * Dᴴ))
    (c : P * K = 1 - D) (e : P = D + (m:ℂ) • (1-D)) (hp : IsUnit P)
    (ht : C.price I ≤ d) (x : vec ι) (l : graphLow C D P I q x) :
    ‖act D x‖^2 ≤ d^2 * q * ‖x‖^2 := by
  obtain ⟨y,a,b⟩ := l
  rw [mul_assoc]
  exact (C.uniform I hi h c e hp ht x y a).trans (mul_le_mul_of_nonneg_left b (sq_nonneg _))

#print axioms PairObserver.Catalog.graph
#print axioms PairObserver.Catalog.uniform
#print axioms PairObserver.graphLow
#print axioms PairObserver.Catalog.energy

end PairObserver
end
