import ChargeLimit.TreeVelocity

/-! Linearization of the actual color insertion, before the average over oriented loops. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

variable {v w : Vec} {f g : ℝ → SU2}

lemma read (h : Path f v) (a : Fin 3) :
    HasDerivAt (fun t => trace (pauli a * (f t).val)) (-Complex.I * (v a:ℂ)) 0 := by
  rw [← recover]
  simp only [trace,diag_apply,Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (h.entries j i).const_mul _

theorem color (h : Path f v) (a : Fin 3) :
    HasDerivAt (fun t => Clover.color (f t) a) ((-1/2:ℂ) * (v a:ℂ)) 0 := by
  apply ((read h a).div_const (2*Complex.I)).congr_deriv
  field_simp

end ChargeLimit.Tree
