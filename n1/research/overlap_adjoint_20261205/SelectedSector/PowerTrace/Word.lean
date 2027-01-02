import PowerTrace.Price

/-! A positive real correcting determinant divides the comparison weight. The massless determinant remains in the numerator and may vanish. -/
namespace XuGap.PowerTrace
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
open MassPair (green filtered deficit transform comparison Form)
variable (v : ℝ) (hv : 0 < v) (h : v ≤ 1) (twice : v^2 = 2*m^2)
local notation "N" => massive U v
local notation "K" => green U m
local notation "X" => deficit U m
local notation "G" => filtered U m v
variable (j : ℕ)
local notation "B" => correction (X^2) j
local notation "R" => transform U m v
local notation "T" => adjusted U m v j
local notation "H" => kinetic U m v j
variable (lo : 2 ≤ n) (even : Even n)
local notation "p" => fun t => Complex.re (vacuum U t)
local notation "P" => comparison U m v

def improved := P / (B).det.re
local notation "Q" => improved U m v j

include g hm u in
theorem real :
    (B).det = ((B).det.re:ℂ) ∧ 1 ≤ (B).det.re :=
  det_bounds _ (MassPair.hermitian U m) (MassPair.defect_norm β U g m hm u) j

include g hm u hv h lo even in
theorem positive : 0 < Q := div_pos (MassPair.positive β U g m hm u v hv h lo even)
  (zero_lt_one.trans_le (real β U g m hm u j).2)

include g hm u hv h lo even in
theorem cheaper : Q ≤ P :=
  div_le_self (MassPair.positive β U g m hm u v hv h lo even).le
    (real β U g m hm u j).2

include g hm u hv h even in
theorem cancel : (orderedMatrix T).det * (Q:ℂ) = 1 := by
  have t : (orderedMatrix T).det = (T).det := Matrix.det_reindex_self (slotOrder n) T
  have e := MassPair.det_cancel β U g m hm u v hv h even
  rw [show (orderedMatrix R).det = (R).det from Matrix.det_reindex_self (slotOrder n) R] at e
  have z := real β U g m hm u j
  have d : ((B).det.re:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le z.2).ne'
  rw [t,adjusted,Matrix.det_mul,improved,Complex.ofReal_div,z.1,Complex.ofReal_re,mul_assoc,
    mul_div_cancel₀ _ d,e]

include g hm u hv h even in
theorem gram_det :
    (star H * H).det.re = (p masslessTuning / Q)^4 := by
  have e : (H).det = ((p masslessTuning / Q : ℝ):ℂ)^2 := by
    rw [kinetic,Matrix.det_mul,Matrix.det_pow,MassPair.det β U g m hm u v hv h even,
      (real β U g m hm u j).1,← mul_pow,← Complex.ofReal_mul,improved]
    congr 2
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  rw [Matrix.det_mul,Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose,e,
    star_pow,Complex.star_def,Complex.conj_ofReal,← pow_add,← Complex.ofReal_pow,
    Complex.ofReal_re]

include g hm u hv h twice lo even in
theorem sandwich :
    0 ≤ Q - p masslessTuning ∧
    Q - p masslessTuning ≤ Q * min 1 (Matrix.trace ((X^2)^(2^j:ℕ))).re := by
  have z := error β U g m hm u v twice j
  rw [gram_det β U g m hm u v hv h j even] at z
  exact MassPair.scalar (actual_pointwise_massless_nonnegative ⟨n,lo,even⟩ β U g)
    (positive β U g m hm u v hv h j lo even) z.1 z.2

include g hm u in
theorem power_trace :
    (Matrix.trace ((X^2)^(2^j:ℕ))).re =
      m^(4*(2^j:ℕ)) *
        (Matrix.trace (((star ((1-D)*K) * ((1-D)*K))^2)^(2^j:ℕ))).re := by
  rw [MassPair.quadratic β U g m hm u,smul_pow,smul_pow,Matrix.trace_smul,
    smul_eq_mul,← Complex.ofReal_pow,← Complex.ofReal_pow,Complex.re_ofReal_mul,← pow_mul,
    ← pow_mul,← mul_assoc (2:ℕ) 2,show (2:ℕ)*2=4 by decide]

end

/-! Every original fermion word has the corrected comparison weight. The same matrix acts on each ordered row. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open ActualU2PfaffianBinomial ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
open MassPair (green filtered deficit transform comparison Form)
variable (v : ℝ) (hv : 0 < v) (h : v ≤ 1) (twice : v^2 = 2*m^2)
local notation "N" => massive U v
local notation "K" => green U m
local notation "X" => deficit U m
local notation "G" => filtered U m v
variable (j : ℕ)
local notation "B" => correction (X^2) j
local notation "R" => transform U m v
local notation "T" => adjusted U m v j
local notation "H" => kinetic U m v j
variable (lo : 2 ≤ n) (even : Even n)
local notation "p" => fun t => Complex.re (vacuum U t)
local notation "P" => comparison U m v
local notation "Q" => improved U m v j
open Matrix
open OrderedBound (length right)
variable {k : ℕ} (F : Fin k → Slot n → ℂ)
local notation "c" => (5/4:ℝ)^j * Real.sqrt (Real.sqrt 2 / m)

include g hm u hv h twice in
theorem charge_norm : ‖(T)ᵀ * majoranaMatrix U masslessTuning * T‖ ≤ 1 := by
  rw [congruence β U g m hm u v hv h]
  exact (norm_mul_le _ _).trans (mul_le_one₀ (BareBound.op_one charge_unitary).le
    (norm_nonneg _) (reduced β U g m hm u v twice j))

include g hm u hv h twice even lo in
theorem word : ‖fieldWord U masslessTuning k F‖ ≤ Q * ∏ i, length (F i ᵥ* T) := by
  have z := RelativeWord.transported F _ _ _ (charge_norm β U g m hm u v hv h twice j)
    (cancel β U g m hm u v hv h j even)
  rw [Complex.norm_real,Real.norm_of_nonneg
    (positive β U g m hm u v hv h j lo even).le] at z
  exact z

include g hm u hv h twice in
theorem equation (a : ℝ) (ha : 0 ≤ a) (f : Slot n → ℂ) :
    length ((equationRow a masslessTuning U f) ᵥ* T) ≤ a * Real.sqrt a * length f := by
  change length (((((a * Real.sqrt a : ℝ):ℂ) • (f ᵥ* massive U masslessTuning))) ᵥ* T) ≤ _
  rw [massive_zero,smul_vecMul,vecMul_vecMul]
  change length (fun i => ((a * Real.sqrt a : ℝ):ℂ) * (f ᵥ* (D*T)) i) ≤ _
  rw [OrderedBound.scalar,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((right _ _).trans (mul_le_of_le_one_left
    (OrderedBound.positive f) (equation_norm β U g m hm u v hv h twice j))) (by positivity)

include g hm u hv h twice in
theorem raw (f : Slot n → ℂ) : length (f ᵥ* T) ≤ c * length f :=
  (right _ _).trans (mul_le_mul_of_nonneg_right (cost β U g m hm u v hv h twice j)
    (OrderedBound.positive f))

include g hm u hv h twice in
theorem gluino (f : Slot n → ℂ) :
    length ((smearedGluinoRow m f) ᵥ* T) ≤
      (5/4:ℝ)^j * Real.sqrt (Real.sqrt 2) * (m^2 * length f) := by
  refine (raw β U g m hm u v hv h twice j _).trans_eq ?_
  rw [OrderedBound.gluino,Real.sqrt_div (Real.sqrt_nonneg _)]
  have z := (Real.sqrt_pos.mpr hm).ne'
  field_simp

end

end
end XuGap.PowerTrace
#print axioms XuGap.PowerTrace.improved
#print axioms XuGap.PowerTrace.real
#print axioms XuGap.PowerTrace.positive
#print axioms XuGap.PowerTrace.cheaper
#print axioms XuGap.PowerTrace.cancel
#print axioms XuGap.PowerTrace.gram_det
#print axioms XuGap.PowerTrace.sandwich
#print axioms XuGap.PowerTrace.power_trace
#print axioms XuGap.PowerTrace.charge_norm
#print axioms XuGap.PowerTrace.word
#print axioms XuGap.PowerTrace.equation
#print axioms XuGap.PowerTrace.raw
#print axioms XuGap.PowerTrace.gluino
