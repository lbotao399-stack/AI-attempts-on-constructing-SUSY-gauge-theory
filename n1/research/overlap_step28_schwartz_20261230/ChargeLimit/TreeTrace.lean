import ChargeLimit.TreeVelocity
import ChargeLimit.TreeNorm

/-! Small-angle cost of a genuine unitary path, using only its first derivative at zero. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

variable {v w : Vec} {f g : ℝ → SU2}

theorem chord (h : Path f v) :
    Tendsto (fun t => Force.chord (f t)^2 / t^2) (𝓝[≠] 0) (𝓝 (lengthSq v / 4)) := by
  have he := h.matrix.tendsto_slope.norm.pow 2
  rw [norm_sq] at he
  refine he.congr' (Eventually.of_forall fun t => ?_)
  rw [slope_def_module,sub_zero,h.initial,norm_smul,norm_inv,Real.norm_eq_abs,
    mul_pow,inv_pow,sq_abs,inv_mul_eq_div]
  rfl

theorem face (h : Path f v) :
    Tendsto (fun t => Force.energy (f t) / t^2) (𝓝[≠] 0) (𝓝 (lengthSq v / 8)) := by
  have he := (chord h).div_const 2
  rw [show lengthSq v / 4 / 2 = lengthSq v / 8 by ring] at he
  exact he.congr' (Eventually.of_forall fun t => by rw [← Force.energy_eq]; ring)

theorem gap (h : Path f v) :
    Tendsto (fun t => (2 - Force.tr (f t)) / t^2) (𝓝[≠] 0) (𝓝 (lengthSq v / 4)) := by
  exact (chord h).congr' (Eventually.of_forall fun t => by
    rw [← Force.energy_eq,Force.energy]; ring)

end ChargeLimit.Tree
