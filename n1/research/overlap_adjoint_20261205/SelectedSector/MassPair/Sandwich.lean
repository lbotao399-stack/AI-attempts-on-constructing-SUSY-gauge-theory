import MassPair.Estimate

/-! Identify the compensated determinant in the original signed orientation. Only strictly positive massive values occur in denominators on the gauge support. -/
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

def comparison := (p m)^2 / p v

include g in
theorem real (s : ℝ) : vacuum U s = (p s : ℂ) :=
  Complex.ext rfl (vacuum_im_zero β U g s)

include g hm u hv h lo even in
theorem positive : 0 < comparison U m v := by
  have a := actual_pointwise_massive_positive ⟨n,lo,even⟩ β U g m hm u
  have b := actual_pointwise_massive_positive ⟨n,lo,even⟩ β U g v hv h
  exact div_pos (pow_pos a 2) b

include g hm u even in
theorem det_green : (K).det = ((p m : ℂ)^2)⁻¹ := by
  have a := congrArg Matrix.det (inverse β U g m hm u)
  rw [Matrix.det_mul,Matrix.det_one,← square β U g m hm u even,real β U g] at a
  exact eq_inv_of_mul_eq_one_left a

include g hm u hv h even in
theorem det :
    (G).det = ((p masslessTuning / comparison U m v : ℝ):ℂ)^2 := by
  rw [filtered,Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,det_green β U g m hm u even,
    ← square_zero β U g even,← square β U g v hv h even,real β U g,real β U g]
  unfold comparison
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

include g hm u hv h even in
theorem gram_det :
    (star G*G).det.re = (p masslessTuning / comparison U m v)^4 := by
  rw [Matrix.det_mul,Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose,
    det β U g m hm u v hv h even,star_pow,Complex.star_def,Complex.conj_ofReal,
    ← pow_add,← Complex.ofReal_pow,Complex.ofReal_re]

end

/-! A pointwise two-mass bound for the exact massless weight. The trace error is truncated at one and includes all zero modes. -/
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

theorem scalar {x y t : ℝ} (a : 0 ≤ x) (b : 0 < y)
    (l : 0 ≤ 1 - (x/y)^4) (e : 1 - (x/y)^4 ≤ t) :
    0 ≤ y-x ∧ y-x ≤ y * min 1 t := by
  have u := div_nonneg a b.le
  have c : x/y ≤ 1 := by
    by_contra! r
    have r' : 1 < (x/y)^4 := one_lt_pow₀ r (by decide)
    linarith
  have d : (x/y)^4 ≤ x/y := pow_le_of_le_one u c (by decide)
  refine ⟨sub_nonneg.mpr ((div_le_one b).mp c),?_⟩
  have w : 1-x/y ≤ min 1 t := le_min (by linarith) (by linarith)
  have z := mul_le_mul_of_nonneg_left w b.le
  rwa [mul_sub,mul_one,mul_div_cancel₀ _ b.ne'] at z

include g hm u hv h twice lo even in
theorem sandwich :
    0 ≤ P - p masslessTuning ∧
    P - p masslessTuning ≤ P * min 1 (Matrix.trace (X^2)).re := by
  have a := error β U g m hm u v twice
  rw [gram_det β U g m hm u v hv h even] at a
  exact scalar (actual_pointwise_massless_nonnegative ⟨n,lo,even⟩ β U g)
    (positive β U g m hm u v hv h lo even) a.1 a.2

include g hm u in
theorem fourth_trace :
    (Matrix.trace (X^2)).re =
      m^4 * (Matrix.trace ((star ((1-D)*K) * ((1-D)*K))^2)).re := by
  rw [quadratic β U g m hm u,smul_pow,Matrix.trace_smul,smul_eq_mul,← Complex.ofReal_pow,
    Complex.re_ofReal_mul,← pow_mul]

end

end
end XuGap.MassPair
#print axioms XuGap.MassPair.comparison
#print axioms XuGap.MassPair.real
#print axioms XuGap.MassPair.positive
#print axioms XuGap.MassPair.det_green
#print axioms XuGap.MassPair.det
#print axioms XuGap.MassPair.gram_det
#print axioms XuGap.MassPair.scalar
#print axioms XuGap.MassPair.sandwich
#print axioms XuGap.MassPair.fourth_trace
