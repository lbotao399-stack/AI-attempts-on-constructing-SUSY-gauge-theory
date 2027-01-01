import ChargeLimit.GLSecond

/-! Matrix exponential link paths followed by the negative half trace of the holonomy. -/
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

def wilsonCost (M : Two) := 1 - trace M / 2

lemma dtrace {t : ℂ} (hf : HasDerivAt f A t) :
    HasDerivAt (fun z => trace (f z)) (trace A) t :=
  (traceLinearMap (Fin 2) ℂ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf

lemma Second.cost (h : Second f A B C) (D : Two) :
    deriv (deriv fun t => wilsonCost (f t * D)) 0 = -trace (C*D) / 2 := by
  have he : deriv (fun t => wilsonCost (f t * D)) =
      fun z => -(trace (deriv f z * D) / 2) := by
    funext z
    exact (((dtrace ((h.regular z).hasDerivAt.mul_const D)).div_const 2).const_sub 1).deriv
  rw [he,neg_div]
  exact ((dtrace (h.second.mul_const D)).div_const 2).neg.deriv

abbrev Legs := Fin 4 → Two

def chain (M : Legs) (t : ℂ) :=
  tangent (M 0) t * tangent (M 1) t * tangent (M 2) t * tangent (M 3) t

def chainSecond (M : Legs) :=
  M 0 * M 0 + M 0 * M 1 + (M 0 * M 1 + M 1 * M 1) +
  (M 0 + M 1) * M 2 + ((M 0 + M 1) * M 2 + M 2 * M 2) +
  (M 0 + M 1 + M 2) * M 3 + ((M 0 + M 1 + M 2) * M 3 + M 3 * M 3)

lemma chain_path (M : Legs) :
    Second (chain M) 1 (M 0 + M 1 + M 2 + M 3) (chainSecond M) := by
  have h :=
    (((tangent_path (M 0)).mul (tangent_path (M 1))).mul
      (tangent_path (M 2))).mul (tangent_path (M 3))
  simp only [mul_one,one_mul] at h
  exact h

end ChargeLimit.VectorLoop
