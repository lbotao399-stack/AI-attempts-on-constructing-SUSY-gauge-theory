import ChargeLimit.IRRegular

/-! The exact rescaled two-hop kernel before taking any limits. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}

def first (i : Fin 4) (a b : Phase) :=
  Screening.vertex a b (Screening.strike i a b)

def second (i : Fin 4) (a b : Phase) :=
  Screening.contact a b (Screening.strike i a b) (Screening.strike i b a)

def expression (i : Fin 4) (r : ℝ) (u v : Space) :=
  let a := z r u
  let b := z r v
  let M := spin (scaled r u)
  let Q := spin (scaled r v)
  ((r:ℂ) * (M * second i a b).trace / 2 -
    (M * first i a b * (Q * first i b a)).trace / 4)

def reduced (i : Fin 4) (r : ℝ) (u v : Space) := (expression i r u v).re

lemma spin_scale (s : ℝ) (M : Spin) : spin (s • M) = s • spin M :=
  Screening.prod_scale _ _ _

lemma expr_eq (i : Fin 4) (hr : r ≠ 0) (u v : Space) :
    expression i r u v = (r:ℂ)^2 * Screening.kernel i (z r u) (z r v) := by
  simp only [expression,scaled_eq hr,spin_scale,smul_mul_assoc,mul_smul_comm,
    trace_smul,Complex.real_smul,Screening.kernel,Screening.twoHop,first,second]
  ring

lemma reduced_eq (i : Fin 4) (hr : r ≠ 0) (u v : Space) :
    reduced i r u v = r^2 * Screening.realKernel i (r • u.ofLp) (r • v.ofLp) := by
  rw [reduced,expr_eq _ hr,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  rfl

end ChargeLimit.Infrared
