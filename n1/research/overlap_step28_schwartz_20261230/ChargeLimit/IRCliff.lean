import ChargeLimit.AnnFourth

/-! Clifford trace identities derived from the actual Euclidean slash. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}

def dirac (u : Space) := slash u.ofLp

lemma dirac_add (u v : Space) : dirac (u+v) = dirac u + dirac v := by
  simp only [dirac,slash,PiLp.add_apply,Complex.ofReal_add,mul_add,add_smul,
    Finset.sum_add_distrib]

lemma dirac_square (u : Space) :
    dirac u * dirac u = (-‖u‖^2:ℝ) • (1:Spin) := by
  rw [dirac,slash_sq,Annulus.squares]

lemma cliff (u v : Space) :
    dirac u * dirac v + dirac v * dirac u =
      (-2 * ⟪u,v⟫_ℝ : ℝ) • (1:Spin) := by
  have he := dirac_square (u+v)
  rw [dirac_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,dirac_square,
    dirac_square,norm_add_sq_real] at he
  linear_combination (norm:=module) he

lemma dirac_trace (u v : Space) :
    (dirac u * dirac v).trace = (-4:ℂ) * ↑⟪u,v⟫_ℝ := by
  have he := congrArg Matrix.trace (cliff u v)
  rw [trace_add,trace_mul_comm (dirac v),trace_smul,trace_one,Complex.real_smul] at he
  norm_num [Dispersion.Spin] at he
  linear_combination he/2

lemma dirac_axis (i : Fin 4) : dirac (Annulus.axis i) = Complex.I • gamma i := by
  rw [dirac,slash,Finset.sum_eq_single i]
  · simp [Annulus.axis]
  · intro j _ hj
    simp [Annulus.axis,hj]
  simp

end ChargeLimit.Infrared
