import ChargeLimit.GXData
import ChargeLimit.GDRatio

/-! Differentiate the actual inverse near the invertible base. Coefficients are specified only by the product identities. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I]
  {f : ℝ → ℝ → Mat I I} {D A B C F : Mat I I}
variable {X Y Z : Mat I I}

lemma inverse_first (h : D * F = 1) (ha : D * X + A * F = 0) : -(F * A * F) = X := by
  have he := congrArg (F * ·) ha
  simp only [Matrix.mul_add,← Matrix.mul_assoc,_root_.mul_eq_one_comm.mp h,Matrix.one_mul,
    Matrix.mul_zero] at he
  exact (eq_neg_of_add_eq_zero_left he).symm

theorem Data2.inverse (hf : Data2 f D A B C) (h : D * F = 1)
    (ha : D * X + A * F = 0) (hb : D * Y + B * F = 0)
    (hc : D * Z + C * F + A * Y + B * X = 0) :
    Data2 (fun x y => (f x y)⁻¹) F X Y Z := by
  have hd : (f 0 0).det ≠ 0 := by
    rw [hf.value]
    exact Matrix.det_ne_zero_of_left_inverse (_root_.mul_eq_one_comm.mp h)
  have hv : (f 0 0)⁻¹ = F := by rw [hf.value,Matrix.inv_eq_right_inv h]
  have hh := Screening.inv_deriv hf.first hd
  have hk := Screening.inv_deriv hf.second hd
  rw [hv,inverse_first h ha] at hh
  rw [hv,inverse_first h hb] at hk
  have ht := ((hh.fun_mul hf.cross).fun_mul hh).fun_neg
  rw [hv,hf.second.deriv] at ht
  have he : -((X * B + F * C) * F + F * B * X) = Z := by
    have hu := congrArg (F * ·) hc
    simp only [Matrix.mul_add,← Matrix.mul_assoc,_root_.mul_eq_one_comm.mp h,Matrix.one_mul,
      Matrix.mul_zero] at hu
    calc
      _ = Z - (Z + F * C * F + F * A * Y + F * B * X) := by
        rw [← inverse_first h ha,← inverse_first h hb]
        simp only [Matrix.add_mul,Matrix.neg_mul,Matrix.mul_neg,← Matrix.mul_assoc]
        abel
      _ = Z := by rw [hu,sub_zero]
  rw [he] at ht
  have hi := ((Screening.det_deriv hf.first).continuousAt.eventually_ne hd).and hf.near
  refine ⟨hv,hh,hk,?_,ht.congr_of_eventuallyEq ?_⟩
  · filter_upwards [hi] with x hx using
      (Screening.inv_deriv hx.2.hasDerivAt hx.1).differentiableAt
  filter_upwards [hi] with x hx using (Screening.inv_deriv hx.2.hasDerivAt hx.1).deriv

end ChargeLimit.VectorLoop.FiniteDet
