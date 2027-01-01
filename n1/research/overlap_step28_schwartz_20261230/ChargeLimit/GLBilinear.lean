import ChargeLimit.GLOrdered
import ChargeLimit.GLAction

/-! Polarization of the ordered two-leg trace. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {p q : Fin 4}
open Complex (I)
variable {α δ x y X Y J K : ℂ}
open NormedSpace (exp)
variable {A B C D F G : Two} {f g : ℂ → Two}

def pairing (y : ℂ) (M N : Legs) := ∑ p, ∑ q, ordered (M p) (N q) y p q

lemma reversed (A B : Two) (y : ℂ) (p q : Fin 4) :
    ordered A B y p q = ordered B A y q p := by
  by_cases h : p < q
  · rw [ordered,ordered,if_pos h,if_neg (not_lt_of_ge h.le),if_pos h]
  by_cases g : q < p
  · rw [ordered,ordered,if_neg h,if_pos g,if_pos g]
  simp [ordered,h,g,add_comm]

lemma pairing_symm (y : ℂ) (M N : Legs) : pairing y M N = pairing y N M := by
  rw [pairing,pairing,Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => reversed _ _ _ _ _

lemma pairing_add (y : ℂ) (M N R : Legs) :
    pairing y (M+N) R = pairing y M R + pairing y N R := by
  simp only [pairing,← Finset.sum_add_distrib,Pi.add_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [ordered,readTrace,add_mul,mul_add,trace_add]
  split_ifs <;> ring

lemma polar_eq (y : ℂ) (M N : Legs) :
    (pairing y (M+N) (M+N) - pairing y M M - pairing y N N)/2 = pairing y M N := by
  rw [pairing_add,pairing_symm y M (M+N),pairing_symm y N (M+N),pairing_add,pairing_add,
    pairing_symm y N M]
  ring

end ChargeLimit.VectorLoop
