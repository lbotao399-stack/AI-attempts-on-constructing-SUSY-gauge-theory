import MarkedProduct.Relative
import MarkedProduct.Selected

/-! The free response on the sum has two mixed terms. Convert an absolute error on the transported response into one relative error on the selected scalar. -/

noncomputable section

open Filter Topology Set Function
open MeasureTheory
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning ChargedWave

namespace MarkedProduct

def target (I : ℝ) := 6*I/Real.pi^4

def tol (r : Rates) (I : ℝ) := (1/r.L)^2 * (target I / 2)

theorem target_pos {I : ℝ} (p : 0 < I) : 0 < target I := by
  unfold target
  positivity

theorem tol_pos (r : Rates) {I : ℝ} (p : 0 < I) : 0 < tol r I := by
  have a := zero_lt_one.trans r.step
  have t := target_pos p
  unfold tol
  positivity

theorem target_scale (a mesh I : ℝ) :
    (a^6/mesh^4) * target I = 2 * coeff a mesh I := by
  unfold ChargedWave.coeff target
  rw [div_mul_div_comm,mul_comm (mesh^4),← mul_div_assoc]
  congr 1
  ring

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem calibrated {T : ℕ → V →ₗ[ℂ] V} {e : V} {v : ℕ → ℝ} {r : Rates}
    {a mesh I d : ℝ} {q : ℕ} (pa : 0 < a) (ph : 0 < mesh) (pI : 0 < I) (p : 0 < d)
    (z : spacing a r.L (q+1) < d ∧ d ≤ spacing a r.L q)
    (j : Aligned T e v r.L q) {F : V →ₗ[ℂ] V →ₗ[ℂ] ℂ} {x : ℂ}
    (exactFit : (d:ℂ)^2 * x = F (level a r.L q T e) (level a r.L q T e))
    (err : ‖(mesh:ℂ)^4 * F e e - (fraction a r.L d q:ℂ)^2 * target I‖ ≤ tol r I) :
    ‖(first v q:ℂ)^2 * x - ↑(2 * coeff a mesh I)‖ ≤ (1:ℝ)/2 * (2 * coeff a mesh I) := by
  have w := zero_lt_one.trans r.step
  have t := scale_error (show 0 < a^6/mesh^4 by positivity)
    (divide_error w (fraction_range pa r.step z).1 (target_pos pI) err)
  rw [target_scale,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_pow,
    ← at_level pa w ph p j exactFit] at t
  exact t

end MarkedProduct

#print axioms MarkedProduct.target_pos
#print axioms MarkedProduct.tol_pos
#print axioms MarkedProduct.target_scale
#print axioms MarkedProduct.calibrated
