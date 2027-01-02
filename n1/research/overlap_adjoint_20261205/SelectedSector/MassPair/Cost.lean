import MassPair.Sandwich

/-! One transformation carries both the massive determinant ratio and the original massless source rows. -/
namespace XuGap.MassPair
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open ActualU2PfaffianBinomial ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
variable (v : ℝ) (hv : 0 < v) (h : v ≤ 1) (twice : v^2 = 2*m^2)
local notation "N" => massive U v
local notation "K" => green U m
local notation "X" => deficit U m
local notation "G" => filtered U m v
variable (lo : 2 ≤ n) (even : Even n)
local notation "p" => fun t => Complex.re (vacuum U t)
local notation "P" => comparison U m v

def transform := (N * root U v) * K

include g hm u hv h in
theorem transform_form : Form U (transform U m v) :=
  product U (product U (massive_form β U g v) (root_form β U g v hv h))
    (green_form β U g m hm u)

include g hv h in
theorem root_square :
    (N * root U v) * (N * root U v) = N := by
  rw [(commute U (root_form β U g v hv h) (massive_form β U g v)).mul_mul_mul_comm]
  change N*N*green U v = N
  rw [mul_assoc,mul_eq_one_comm.mp (inverse β U g v hv h),mul_one]

include g hm u hv h in
theorem transform_square :
    transform U m v * transform U m v = (N*K)*K := by
  have c := commute U (green_form β U g m hm u)
    (product U (massive_form β U g v) (root_form β U g v hv h))
  rw [transform,c.mul_mul_mul_comm,root_square β U g v hv h,mul_assoc]

include g hm u hv h in
theorem transformed :
    D * (transform U m v * transform U m v) = G := by
  have a := product U (massive_form β U g v) (green_form β U g m hm u)
  rw [transform_square β U g m hm u v hv h,
    (commute U a (green_form β U g m hm u)).eq,← mul_assoc,filtered]

include g hm u hv h in
theorem form_identity :
    (transform U m v)ᵀ * majoranaMatrix U masslessTuning * transform U m v = charge * G := by
  have a := transform_form β U g m hm u v hv h
  rw [majoranaMatrix,massive_zero,← mul_assoc,a.charge,mul_assoc charge,
    (commute U a (dirac β U g)).eq,mul_assoc,mul_assoc,transformed β U g m hm u v hv h]

end

/-! The two-mass transformation preserves the unit cost for equation rows. Every unrestricted row costs at most the fourth root of two divided by the square root of the smaller mass. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open ActualU2PfaffianBinomial ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
variable (v : ℝ) (hv : 0 < v) (h : v ≤ 1) (twice : v^2 = 2*m^2)
local notation "N" => massive U v
local notation "K" => green U m
local notation "X" => deficit U m
local notation "G" => filtered U m v
variable (lo : 2 ≤ n) (even : Even n)
local notation "p" => fun t => Complex.re (vacuum U t)
local notation "P" => comparison U m v
local notation "R" => transform U m v

include g hv h even in
theorem det_root :
    (N * root U v).det = (p v : ℂ) := by
  rw [Matrix.det_mul,← square β U g v hv h even,pow_two,mul_assoc,
    mul_comm (vacuum U v) (root U v).det,unit β U g v hv h even,mul_one,real β U g]

include g hm u hv h even in
theorem det_cancel : (orderedMatrix R).det * (P:ℂ) = 1 := by
  have e : (orderedMatrix R).det = (R).det := Matrix.det_reindex_self (slotOrder n) R
  have a := unit β U g m hm u even
  have b := unit β U g v hv h even
  rw [real β U g] at a b
  have x := right_ne_zero_of_mul_eq_one a
  have y := right_ne_zero_of_mul_eq_one b
  rw [e,transform,Matrix.det_mul,det_root β U g v hv h even,det_green β U g m hm u even]
  unfold comparison
  push_cast
  field_simp

include g hm u twice in
theorem quotient : ‖N*K‖ ≤ Real.sqrt 2 := by
  rw [Real.le_sqrt (norm_nonneg _) (by norm_num),pow_two,
    ← CStarRing.norm_star_mul_self,doubled β U g m hm u v twice]
  exact (norm_add_le _ _).trans (by rw [norm_one]; linarith [defect_norm β U g m hm u])

include g hm u hv h twice in
theorem cost : ‖R‖ ≤ Real.sqrt (Real.sqrt 2 / m) := by
  have a := transform_form β U g m hm u v hv h
  rw [Real.le_sqrt (norm_nonneg _) (by positivity),
    ← RelativeWord.square _ (adjoint β U g a a),transform_square β U g m hm u v hv h,
    div_eq_mul_inv]
  exact (norm_mul_le _ _).trans
    (mul_le_mul (quotient β U g m hm u v twice) (low_cost β U g m hm u)
      (norm_nonneg _) (Real.sqrt_nonneg _))

include g hm u hv h twice in
theorem equation_norm : ‖D*R‖ ≤ 1 := by
  have a := transform_form β U g m hm u v hv h
  have b := product U (dirac β U g) a
  have e : ‖D*R‖^2 ≤ 1 := by
    rw [← RelativeWord.square _ (adjoint β U g b b),
      (commute U a (dirac β U g)).mul_mul_mul_comm,mul_assoc,
      transformed β U g m hm u v hv h]
    have d := BareBound.dirac masslessTuning U
    rw [massive_zero,show max 1 |masslessTuning|=1 by norm_num [masslessTuning]] at d
    exact (norm_mul_le _ _).trans (mul_le_one₀ d (norm_nonneg _)
      (reduced β U g m hm u v twice))
  nlinarith

end

end
end XuGap.MassPair
#print axioms XuGap.MassPair.transform
#print axioms XuGap.MassPair.transform_form
#print axioms XuGap.MassPair.root_square
#print axioms XuGap.MassPair.transform_square
#print axioms XuGap.MassPair.transformed
#print axioms XuGap.MassPair.form_identity
#print axioms XuGap.MassPair.det_root
#print axioms XuGap.MassPair.det_cancel
#print axioms XuGap.MassPair.quotient
#print axioms XuGap.MassPair.cost
#print axioms XuGap.MassPair.equation_norm
