import ChargeLimit.GLBilinear
import ChargeLimit.GLTransport

/-! Wilson Hessian from ordinary derivatives at the identity of the exponential tangent chart, in the signed link variables. -/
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

def diagonalCost (z : Vec) (M : Legs) :=
  deriv (deriv fun t => wilsonCost (path z M t)) 0

def hessian (z : Vec) (M N : Legs) :=
  (diagonalCost z (M+N) - diagonalCost z M - diagonalCost z N)/2

lemma diagonal_pair (M : Legs) (y : ℂ) :
    -trace (chainSecond M * torus y) / 2 = pairing y M M := by
  simp (config := {decide := true}) only [pairing,Fin.sum_univ_four,ordered,readTrace,
    chainSecond,add_mul,trace_add,ite_true,ite_false]
  ring

lemma path_cost (z : Vec) (M : Legs) :
    diagonalCost z M = pairing (prefixAngles z 3) (lifted z M) (lifted z M) := by
  unfold diagonalCost
  simp_rw [path_eq]
  rw [(chain_path (lifted z M)).cost,diagonal_pair]

theorem exponential_hessian (z : Vec) (M N : Legs) :
    hessian z M N = pairing (prefixAngles z 3) (lifted z M) (lifted z N) := by
  have h : lifted z (M+N) = lifted z M + lifted z N := by
    funext p
    simp only [lifted,Pi.add_apply,acted,mul_add,add_mul]
  rw [hessian,path_cost,path_cost,path_cost,h,polar_eq]

end ChargeLimit.VectorLoop
