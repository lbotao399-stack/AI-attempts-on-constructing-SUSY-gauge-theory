import MassPair.Cost

/-! A compensated comparison for every rank of the literal massless word. The determinant multiplies all rows together, once. -/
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
local notation "R" => transform U m v
open Matrix
open OrderedBound (length right)
variable {k : ℕ} (F : Fin k → Slot n → ℂ)

include g hm u hv h twice in
theorem charge_norm :
    ‖(R)ᵀ * majoranaMatrix U masslessTuning * R‖ ≤ 1 := by
  rw [form_identity β U g m hm u v hv h]
  refine (norm_mul_le _ _).trans (mul_le_one₀ ?_ (norm_nonneg _)
    (reduced β U g m hm u v twice))
  rw [ActualU2SpinReality.charge_eq]
  exact (norm_mul_le _ _).trans (by rw [norm_neg,BareBound.norm_J,BareBound.norm_chir,one_mul])

include g hm u hv h twice even lo in
theorem word :
    ‖fieldWord U masslessTuning k F‖ ≤ P * ∏ j, length (F j ᵥ* R) := by
  have p0 := positive β U g m hm u v hv h lo even
  have d := RelativeWord.transported F _ _ _ (charge_norm β U g m hm u v hv h twice)
    (det_cancel β U g m hm u v hv h even)
  rw [Complex.norm_real,Real.norm_of_nonneg p0.le] at d
  exact d

include g hm u hv h twice in
theorem equation (a : ℝ) (ha : 0 ≤ a) (f : Slot n → ℂ) :
    length ((equationRow a masslessTuning U f) ᵥ* R) ≤ a * Real.sqrt a * length f := by
  change length (((((a * Real.sqrt a : ℝ):ℂ) • (f ᵥ* massive U masslessTuning))) ᵥ* R) ≤ _
  rw [massive_zero,smul_vecMul,vecMul_vecMul]
  change length (fun i => ((a * Real.sqrt a : ℝ):ℂ) * (f ᵥ* (D*R)) i) ≤ _
  rw [OrderedBound.scalar,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((right _ _).trans (mul_le_of_le_one_left
    (OrderedBound.positive f) (equation_norm β U g m hm u v hv h twice))) (by positivity)

include g hm u hv h twice in
theorem raw (f : Slot n → ℂ) :
    length (f ᵥ* R) ≤ Real.sqrt (Real.sqrt 2 / m) * length f :=
  (right _ _).trans (mul_le_mul_of_nonneg_right (cost β U g m hm u v hv h twice)
    (OrderedBound.positive f))

end

/-! The comparison density is dominated by the original massive vacuum at the smaller mass. -/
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

include g hv h in
theorem quotient_le (a : 0 ≤ m) (b : m ≤ v) :
    ‖M * green U v‖ ≤ 1 := by
  have e : M = ((m/v:ℝ):ℂ) • N + ((1-m/v:ℝ):ℂ) • D := by
    rw [RelativeWord.line,RelativeWord.line,smul_add,smul_smul,
      ← Complex.ofReal_mul,div_mul_cancel₀ _ hv.ne']
    module
  have t := div_nonneg a hv.le
  have s : 0 ≤ 1 - m/v := sub_nonneg.mpr ((div_le_one hv).mpr b)
  have c : ‖D * green U v‖ ≤ 1 := RelativeWord.contraction β U g v hv h
  rw [e,add_mul,smul_mul_assoc,smul_mul_assoc,mul_eq_one_comm.mp (inverse β U g v hv h)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg t,Real.norm_of_nonneg s,norm_one]
  nlinarith

include g hv h lo even in
theorem monotone (a : 0 ≤ m) (b : m ≤ v) : p m ≤ p v := by
  have d := root_form β U g v hv h
  have c : ‖(root U v)ᵀ * majoranaMatrix U m * root U v‖ ≤ 1 := by
    rw [majoranaMatrix,← mul_assoc,d.charge,mul_assoc charge,
      (commute U d (massive_form β U g m)).eq,mul_assoc,mul_assoc]
    refine (norm_mul_le _ _).trans (mul_le_one₀ ?_ (norm_nonneg _)
      (quotient_le β U g m v hv h a b))
    rw [ActualU2SpinReality.charge_eq]
    exact (norm_mul_le _ _).trans (by rw [norm_neg,BareBound.norm_J,BareBound.norm_chir,one_mul])
  have t : ‖fieldWord U m 0 (fun j => Fin.elim0 j)‖ ≤
      ‖vacuum U v‖ * ∏ j : Fin 0, OrderedBound.length
        ((Fin.elim0 j : Slot n → ℂ) ᵥ* root U v) :=
    RelativeWord.transported (fun j : Fin 0 => Fin.elim0 j) _ _ _ c
      (RelativeWord.cancel β U g v hv h even)
  rw [fieldWord_empty,Finset.univ_eq_empty,Finset.prod_empty,mul_one,
    RelativeWord.value β U g v hv h lo even] at t
  exact (Complex.re_le_norm _).trans t

include g hm u hv h twice lo even in
theorem upper : P ≤ p m := by
  have a := actual_pointwise_massive_positive ⟨n,lo,even⟩ β U g m hm u
  have b := actual_pointwise_massive_positive ⟨n,lo,even⟩ β U g v hv h
  unfold comparison
  rw [div_le_iff₀ b,pow_two]
  exact mul_le_mul_of_nonneg_left (monotone β U g m v hv h lo even hm.le (by nlinarith)) a.le

end

end
end XuGap.MassPair
#print axioms XuGap.MassPair.charge_norm
#print axioms XuGap.MassPair.word
#print axioms XuGap.MassPair.equation
#print axioms XuGap.MassPair.raw
#print axioms XuGap.MassPair.quotient_le
#print axioms XuGap.MassPair.monotone
#print axioms XuGap.MassPair.upper
