import ChargeLimit.Periodic.Variation

/-! Bound the external difference by the mesh, and the internal differences by their actual routed energy weights. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FiniteDet (momentum slot)
open Screening (mesh mesh_pos)
open Infrared (z)
variable {N : ℕ+} {h m n K : ℝ} {u v w : Space} {x y : Lattice N}
  {i j a b : Fin 4} {c : Root} {s : Bool} {t : ℂ}
open RealWave (Pair)
open FiniteDet (flat move translate)
open scoped ComplexConjugate
open FlatGauge (block Uop F B scale χ)
open FiniteDet (coeff signal)
variable {a₁ a₂ b₁ b₂ d e g k : Fin 4} {α β γ δ X Y U V Z : ℂ}

lemma linear_diff (u : Space) (a : Fin 4) : ‖diff 1 u a‖ ≤ |u a| := by
  have he := congrArg norm (diff_square 1 u a)
  rw [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_pow,abs_mul,← sq] at he
  have h := mul_le_of_le_one_right (abs_nonneg (u a)) (Real.abs_sinc_le_one (1 * u a / 2))
  exact le_of_sq_le_sq (he.le.trans (pow_le_pow_left₀ (by positivity) h 2)) (abs_nonneg _)

lemma same_diff (he : z 1 v = z 1 u) (a : Fin 4) : diff 1 u a = diff 1 v a := by
  have hv := diff_eq 1 v a
  have hu := diff_eq 1 u a
  simp only [Complex.ofReal_one,one_mul,he] at hv hu
  exact hu.trans hv.symm

lemma curl_le {r : ℝ} (hr : ∀ k, ‖diff 1 u k‖ ≤ r) (a d e : Fin 4) :
    ‖curl 1 u a d e‖ ≤ 2*r := by
  rw [curl,wedge,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  all_goals
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (inc_norm ..)).trans (hr _)

lemma incoming (h : ℝ) (u : Space) (a d e : Fin 4) :
    ‖curl 1 u a d e‖ ≤ 2 * weight h u :=
  curl_le (diff_le h u) a d e

lemma outgoing (h : ℝ) (he : z 1 v = z 1 (u+w)) (a d e : Fin 4) :
    ‖curl 1 (u+w) a d e‖ ≤ 2 * weight h v :=
  curl_le (fun k => by rw [same_diff he]; exact diff_le h v k) a d e

lemma external (N : ℕ+) (j k : Fin 4) :
    |FiniteDet.wave N j 1 k| ≤ mesh N := by
  simp only [FiniteDet.wave,Int.cast_one,one_mul,PiLp.smul_apply,smul_eq_mul,Infrared.axis_apply]
  split <;> simp [abs_of_pos (mesh_pos N),(mesh_pos N).le]

end ChargeLimit.VectorLoop.WindowBound
