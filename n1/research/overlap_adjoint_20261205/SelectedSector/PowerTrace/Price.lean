import PowerTrace.Charge

/-! The same correcting matrix acts on both legs of the undivided word. Its fourth power acts on the Gram matrix. -/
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

def adjusted := R * B
def kinetic := G * B^2

local notation "T" => adjusted U m v j
local notation "H" => kinetic U m v j

include g hm u hv h in
theorem congruence :
    (T)ᵀ * majoranaMatrix U masslessTuning * T = charge * H := by
  have c := correction_commutes β U g m hm u j (filter_form β U g m hm u v)
  rw [adjusted,Matrix.transpose_mul,mul_assoc (B)ᵀ (R)ᵀ,mul_assoc (B)ᵀ,← mul_assoc ((R)ᵀ * _) R B,
    MassPair.form_identity β U g m hm u v hv h,mul_assoc charge G B,← mul_assoc (B)ᵀ,charge_correction β U g m hm u,
    mul_assoc,← mul_assoc B,c.symm.eq,mul_assoc,kinetic,pow_two B]

include g hm u twice in
theorem gram : star H * H = 1 - residual (X^2) j := by
  have a : Commute B (X^2) := (central _ (Commute.refl _) j).symm
  have c := ((Commute.one_right _).sub_right a).pow_left 2
  rw [kinetic,star_mul,star_pow,self,← mul_assoc,mul_assoc _ (star G),
    MassPair.fourth β U g m hm u v twice,c.eq,mul_assoc,← pow_add,
    residual,sub_sub_cancel]

include g hm u twice in
theorem reduced : ‖H‖ ≤ 1 := by
  have z := contraction X (MassPair.hermitian U m)
    (MassPair.defect_norm β U g m hm u) j
  rw [← gram β U g m hm u v twice,CStarRing.norm_star_mul_self] at z
  nlinarith

include g hm u twice in
theorem error :
    0 ≤ 1 - (star H * H).det.re ∧
      1 - (star H * H).det.re ≤ (Matrix.trace ((X^2)^(2^j:ℕ))).re := by
  have z := MassPair.trace_bound H (reduced β U g m hm u v twice j)
  rw [gram β U g m hm u v twice,sub_sub_cancel] at z
  rw [gram β U g m hm u v twice]
  exact ⟨z.1,z.2.trans (trace_bound _ (MassPair.hermitian U m)
    (MassPair.defect_norm β U g m hm u) j)⟩

end

/-! Control the two types of source rows. The extra polynomial factor is absent on equation rows. -/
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

include g hm u hv h twice in
theorem cost : ‖T‖ ≤ (5/4:ℝ)^j * Real.sqrt (Real.sqrt 2 / m) := by
  rw [adjusted,mul_comm ((5/4:ℝ)^j)]
  exact (norm_mul_le _ _).trans
    (mul_le_mul (MassPair.cost β U g m hm u v hv h twice)
      (norm_bound _ (MassPair.hermitian U m) (MassPair.defect_norm β U g m hm u) j)
      (norm_nonneg _) (Real.sqrt_nonneg _))

include g hm u hv h in
theorem normal : Commute (star (D*T)) (D*T) := by
  have a := MassPair.product U (MassPair.dirac β U g)
    (MassPair.transform_form β U g m hm u v hv h)
  have c := correction_commutes β U g m hm u j a
  rw [adjusted,← mul_assoc,star_mul,self]
  have d := c.star_star
  rw [self] at d
  exact (c.symm.mul_right (Commute.refl _)).mul_left
    ((MassPair.adjoint β U g a a).mul_right d)

include g hm u hv h twice in
theorem equation_norm : ‖D*T‖ ≤ 1 := by
  have r := MassPair.transform_form β U g m hm u v hv h
  have c := correction_commutes β U g m hm u j
    (MassPair.product U (MassPair.dirac β U g) r)
  have a : ‖D*T‖^2 ≤ 1 := by
    rw [← RelativeWord.square _ (normal β U g m hm u v hv h j),
      adjusted,← mul_assoc D R,c.symm.mul_mul_mul_comm,
      (MassPair.commute U r (MassPair.dirac β U g)).mul_mul_mul_comm,
      mul_assoc D D,MassPair.transformed β U g m hm u v hv h,mul_assoc,← pow_two]
    have d := BareBound.dirac masslessTuning U
    rw [massive_zero,show max 1 |masslessTuning|=1 by norm_num [masslessTuning]] at d
    exact (norm_mul_le _ _).trans (mul_le_one₀ d (norm_nonneg _)
      (reduced β U g m hm u v twice j))
  nlinarith

end

end
end XuGap.PowerTrace
#print axioms XuGap.PowerTrace.adjusted
#print axioms XuGap.PowerTrace.kinetic
#print axioms XuGap.PowerTrace.congruence
#print axioms XuGap.PowerTrace.gram
#print axioms XuGap.PowerTrace.reduced
#print axioms XuGap.PowerTrace.error
#print axioms XuGap.PowerTrace.cost
#print axioms XuGap.PowerTrace.normal
#print axioms XuGap.PowerTrace.equation_norm
