import ChargeLimit.GLGradient

/-! Oriented face contraction with no continuum substitution. The two orientations count one physical plaquette. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}

abbrev Vec := Fin 4 → ℂ
abbrev Tile := Fin 4 → Fin 4 → ℂ

def wedge (x : Vec) (a m n : Fin 4) := x m * inc n a - x n * inc m a
def faces (f : Tile) := (∑ m, ∑ n, f m n) / 2

lemma inc_sum (f : Vec) (i : Fin 4) : (∑ a, f a * inc a i) = f i := by
  simp [inc]

lemma skew (x : Vec) (a m n : Fin 4) : wedge x a n m = -wedge x a m n := by
  rw [wedge,wedge,neg_sub]

lemma contract (x y : Vec) (a b : Fin 4) :
    faces (fun m n => wedge x a m n * wedge y b m n) =
      (∑ m, x m * y m) * inc a b - x b * y a := by
  have hs : (∑ m, ∑ n, wedge x a m n * (y n * inc m b)) =
      -(∑ m, ∑ n, wedge x a m n * (y m * inc n b)) := by
    rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ => by rw [skew x a m n,neg_mul]
  have he (m : Fin 4) : (∑ n, wedge x a m n * (y m * inc n b)) = wedge x a m b * y m := by
    simp only [← mul_assoc]
    exact inc_sum (fun n => wedge x a m n * y m) b
  have hf (m : Fin 4) : wedge x a m b * y m = x m * y m * inc a b - x b * (y m * inc m a) := by
    rw [wedge,inc_symm b a]
    ring
  have hw (m n : Fin 4) :
      wedge x a m n * wedge y b m n =
        wedge x a m n * (y m * inc n b) - wedge x a m n * (y n * inc m b) := by
    rw [← mul_sub]; rfl
  simp only [faces,hw,Finset.sum_sub_distrib]
  rw [hs]
  simp only [he,hf,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,inc_sum]
  ring

end ChargeLimit.VectorLoop
