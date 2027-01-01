import ChargeLimit.GLHessian
import ChargeLimit.GLBackground

/-! The Fourier kernel is the polarized Hessian of the four-link action in exponential coordinates for every complex amplitude. -/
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

theorem wilson_identity (c : Root) (i : Fin 4) (r : ℝ) (v u w : Space)
    (a b m n : Fin 4) (x y : ℂ) :
    hessian (background i r w m n x y) (row c r v a m n) (column c r u b m n) =
      kernel (charge c) i r v u w a b m n x y := by
  rw [exponential_hessian,pairing,kernel]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [lifted,lifted,row,column,acted_scale,acted_scale,ordered_scale,transported_trace]
  simp only [background_prefix,multiplier,wave,turn,phase]
  have he : (x * transport i r w m n q + y * transport i r (-w) m n q) -
      (x * transport i r w m n p + y * transport i r (-w) m n p) =
      x * (transport i r w m n q - transport i r w m n p) +
      y * (transport i r (-w) m n q - transport i r (-w) m n p) := by ring
  rw [he]

def wilsonEntry (c : Root) (i : Fin 4) (r : ℝ) (v u w : Space) (a b : Fin 4) (x y : ℂ) :=
  faces fun m n => hessian (background i r w m n x y) (row c r v a m n) (column c r u b m n)

lemma entry_eq (c : Root) (i : Fin 4) (r : ℝ) (v u w : Space) (a b : Fin 4) :
    wilsonEntry c i r v u w a b = entry (charge c) i r v u w a b := by
  funext x y
  unfold wilsonEntry entry
  simp_rw [wilson_identity]

end ChargeLimit.VectorLoop
