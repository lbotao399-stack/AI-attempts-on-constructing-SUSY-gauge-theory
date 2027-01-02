import YM.Extra.WILSON_STARTUP.Curvature
import YM.CF.Matter.Rep
import YM.CF.Thera.Lawn

/-! Exact relation between the plaquette price and the Lie algebra curvature
for the two-dimensional defining representation, in the physical color norm. -/
namespace Paper.ConnectedCutoff
open YM YM.CF Matrix
open scoped Matrix.Norms.Frobenius

private lemma adjoint_eq (u : SU.E) :
    star (SU.fund u) = (SU.fund u).adjugate := by
  have e : SU.fund u * (SU.fund u).adjugate = 1 := by
    rw [Matrix.mul_adjugate, SU.fund_det, one_smul]
  calc
    _ = star (SU.fund u) * (SU.fund u * (SU.fund u).adjugate) := by rw [e,mul_one]
    _ = _ := by rw [← mul_assoc, (SU.fund_U u).1,one_mul]

private lemma trace_real (u : SU.E) :
    ((SU.fund u).trace.re : ℂ) = (SU.fund u).trace := by
  apply Complex.conj_eq_iff_re.mp
  change star (SU.fund u).trace = _
  rw [← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose,
    adjoint_eq, Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two, add_comm]

private lemma fundamental_sum (u : SU.E) :
    SU.fund u + star (SU.fund u) = (SU.fund u).trace • (1 : YM.CF.Op SU.F) := by
  rw [adjoint_eq, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two, add_comm]

/-- No small-field hypothesis is needed. The center element at price two
also has zero curvature. -/
theorem curvature_sq (u : SU.E) : ‖SU.group.curvature u‖ ^ 2 =
    SU.group.price u * (2 - SU.group.price u) := by
  let A := SU.fund u
  have h : (1/2 : ℝ) • (A - star A) ∈ SU.group.lie := by
    apply Thera.league.mpr
    change star ((1/2 : ℝ) • (A - star A)) = -((1/2:ℝ) • (A - star A)) ∧
      Matrix.trace ((1/2:ℝ) • (A - star A)) = 0
    constructor
    · rw [star_smul,star_trivial,star_sub,star_star,← neg_sub A,smul_neg]
    · rw [Matrix.trace_smul, Matrix.trace_sub, show star A = A.adjugate from adjoint_eq u,
        Matrix.adjugate_fin_two]
      simp [Matrix.trace_fin_two,add_comm]
  have hC : SU.group.colorMat (SU.group.curvature u) = (1/2:ℝ) • (A - star A) :=
    SU.group.colorMat_project_self h
  have hsq : (A - star A) * (A - star A) =
      ((A.trace)^2 - 4) • (1 : YM.CF.Op SU.F) := by
    have a : A * star A = 1 := (SU.fund_U u).2
    have b : star A * A = 1 := (SU.fund_U u).1
    calc
      _ = (A + star A)*(A + star A) - 4 • (1 : YM.CF.Op SU.F) := by
        simp only [add_mul, mul_add, sub_mul, mul_sub, a, b]
        abel
      _ = _ := by
        rw [show A + star A = A.trace • (1 : YM.CF.Op SU.F) from fundamental_sum u,
          smul_mul_smul_comm,one_mul,sub_smul,pow_two]
        rw [show (4:ℂ) = ↑(4:ℕ) by norm_num, Nat.cast_smul_eq_nsmul]
  have t := SU.group.trace_color (SU.group.curvature u) (SU.group.curvature u)
  rw [hC, real_inner_self_eq_norm_sq] at t
  change -(Matrix.trace (((1/2:ℝ) • (A - star A)) * ((1/2:ℝ) • (A - star A)))).re =
    (↑(2:ℕ):ℝ) * ‖SU.group.curvature u‖ ^ 2 at t
  rw [smul_mul_smul_comm, hsq, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
    show Fintype.card SU.F = 2 from Fintype.card_fin 2, ← (show (A.trace.re : ℂ) = _ from trace_real u)] at t
  change _ = (1 - A.trace.re / (↑(2:ℕ):ℝ)) * (2 - (1 - A.trace.re / (↑(2:ℕ):ℝ)))
  norm_num [smul_eq_mul, Complex.real_smul, pow_two] at t ⊢
  linarith
end Paper.ConnectedCutoff
