import ChargeLimit.GHKernel

/-! The full gradient and Wilson Hessian at constant real link angle are diagonal in periodic momentum. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.Holonomy

open Matrix
open Annulus (axis index boxes)
open Infrared (z)
open Screening (mesh mesh_pos)
open FiniteDet (momentum slot)
variable {N : ℕ+} {i j a b m n : Fin 4} {c : Root} {r h t s l μ : ℝ} {u v w : Space}
open Complex (I)
open RealWave (R W G Q link corners energy)
variable {p q : Fin 4} {x y : ℂ}
open Screening (Sites)
open FiniteDet (coeff)
variable {M A B D : Type} [DecidableEq M]

def diag (X : M → Mat A B) := slot (Equiv.refl M) X

def label (c : Root) (i : Fin 4) (t : ℝ) (k : Lattice N) := shift c i t (momentum k)

lemma link_one (i : Fin 4) (t : ℝ) (x : Lattice N) (a : Fin 4) :
    link (1 : Sites N) i t x a = angle t * inc a i := by
  simp [link,RealWave.angle,angle]

lemma corners_one (i : Fin 4) (t : ℝ) (x : Lattice N) (a b : Fin 4) :
    corners (1 : Sites N) i t x a b = background i 1 0 a b (angle t) 0 := by
  funext p
  fin_cases p <;> simp [corners,link_one,background,sample,z,Dispersion.phase]

theorem gradient_diag (N : ℕ+) (i : Fin 4) (c : Root) (h t : ℝ) :
    R (1 : Sites N) i c t =
      diag (fun k : Lattice N => (grad (charge c) i).base 1 h (label c i t k)) := by
  ext ⟨p,a⟩ ⟨q,b⟩
  cases b
  simp only [R,link_one,← Finset.sum_mul,FiniteDet.coeff_sum,diag,slot,of_apply,Equiv.refl_apply]
  split
  · rw [one_mul,label]
    have ht := (gradient_entries c i 1 h (shift c i t (momentum q)) 0 a).1
    simpa only [neighbor,zero_add,zero_mul,mul_zero,Complex.exp_zero,Complex.ofReal_one,one_mul,
      phase_shift,rot,mul_assoc] using! ht
  rw [zero_mul]

theorem wilson_diag (N : ℕ+) (i : Fin 4) (c : Root) (h t : ℝ) :
    W (1 : Sites N) i c t =
      diag (fun k : Lattice N => (wilson (charge c) i).base 1 h (label c i t k)) := by
  ext ⟨p,a⟩ ⟨q,b⟩
  simp only [W,corners_one,← Finset.sum_mul,FiniteDet.coeff_sum,diag,slot,of_apply,Equiv.refl_apply]
  split
  · subst p
    rw [one_mul]
    exact wilson_shift c i t h (momentum q) a b
  rw [zero_mul]

end ChargeLimit.VectorLoop.Holonomy
