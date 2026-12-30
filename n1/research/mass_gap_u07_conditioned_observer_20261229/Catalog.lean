import PairObserver.Cost
import PairObserver.Parity

/-! One retained catalog. Each positive-weight block supplies the two signs of its actual minor. -/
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

structure Catalog (K : Matrix ι ι ℂ) (p : Finset L → ℝ) (m R : ℝ) where
  U : (I : Finset L) → Matrix (↥I × Fin 2) ι ℂ
  J : (I : Finset L) → Matrix (↥I × Fin 2) (↥I × Fin 2) ℂ
  cap : ∀ I, ‖U I‖ ≤ R
  pos : ∀ I, 0 ≤ p I
  mass : 0 < m
  mirror : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ)
  old : ∀ I : Finset L, 0 < p I →
    Nonempty (Deletions K (U I) (J I) (p I) (fun i : I => p (I.erase i)))

variable (A : Catalog K p m R)

def Catalog.price (I : Finset L) : ℝ := factor K (A.U I) (A.J I)

def Catalog.cell (I : Finset L) := conditioned K (A.U I) (A.J I)

theorem Catalog.each (I : Finset L) :
    p I * m * (A.price I)^2 ≤ 2 * p I * m + 4 * R^2 * ∑ i ∈ I, p (I.erase i) := by
  rw [sum_subtype I (p := fun i => i ∈ I) (fun _ => Iff.rfl) (fun i => p (I.erase i))]
  exact paid_factor A.mass.le (A.pos I) (A.cap I) _ (fun _ => A.pos _) (A.old I) A.mirror

theorem Catalog.all [Fintype L] (b : Bool) :
    m * (∑ I ∈ classOfSize L b, p I * (A.price I)^2) ≤
      2 * m * (∑ I ∈ classOfSize L b, p I) +
      4 * R^2 * Fintype.card L * (∑ I ∈ classOfSize L (!b), p I) := by
  calc
    _ = ∑ I ∈ classOfSize L b, p I * m * (A.price I)^2 := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ I ∈ classOfSize L b, (2 * p I * m + 4 * R^2 * ∑ i ∈ I, p (I.erase i)) :=
      sum_le_sum fun I _ => A.each I
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,← mul_sum,← mul_sum, mul_assoc (4*R^2)]
      refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left (counted p b A.pos)
        (by positivity))
      ring

theorem Catalog.kinetic (I : Finset L) (D : Matrix ι ι ℂ) (h : ‖D * K‖ ≤ 1) :
    ‖D * A.cell I‖ ≤ A.price I :=
  (test_norm D).trans (mul_le_of_le_one_left (factor_nonneg _ _ _) h)

#print axioms PairObserver.Catalog
#print axioms PairObserver.Catalog.price
#print axioms PairObserver.Catalog.cell
#print axioms PairObserver.Catalog.each
#print axioms PairObserver.Catalog.all
#print axioms PairObserver.Catalog.kinetic

end PairObserver
end
