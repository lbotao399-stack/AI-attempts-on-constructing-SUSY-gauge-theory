import ChargeLimit.GLWilsonIdentity
import ChargeLimit.GLNeighbor

/-! Matching of all zero, single and mixed entries used in the completed reference, with the same charge on every block. -/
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

theorem wilson_entries (c : Root) (i : Fin 4) (r h : ℝ) (u w : Space) (a b : Fin 4) :
    let P := wilson (charge c) i
    wilsonEntry c i r u u w a b 0 0 = (r:ℂ)^2 * P.base r h u a b ∧
    HasDerivAt (fun x => wilsonEntry c i r (u+w) u w a b x 0) ((r:ℂ)*P.hop r h u w a b) 0 ∧
    HasDerivAt (fun y => deriv (fun x => wilsonEntry c i r u u w a b x y) 0)
      (P.both r h u w a b) 0 := by
  simp only [entry_eq]
  refine ⟨?_,entry_first _ _ _ _ _ _ _ _,entry_both _ _ _ _ _ _ _ _⟩
  simp only [entry,faces,kernel_free,wilson,bare,of_apply,← Finset.mul_sum,mul_div_assoc]

theorem gradient_entries (c : Root) (i : Fin 4) (r h : ℝ) (u w : Space) (a : Fin 4) :
    let P := grad (charge c) i
    neighbor (charge c) i r u a 0 0 = (r:ℂ) * P.base r h u a () ∧
    HasDerivAt (fun x => neighbor (charge c) i r u a x 0) (P.hop r h u w a ()) 0 ∧
    (r:ℂ) * deriv (fun y => deriv (fun x => neighbor (charge c) i r u a x y) 0) 0 =
      P.both r h u w a () := by
  refine ⟨?_,neighbor_first ..,neighbor_both ..⟩
  simp [neighbor,grad,diff_eq]

end ChargeLimit.VectorLoop
