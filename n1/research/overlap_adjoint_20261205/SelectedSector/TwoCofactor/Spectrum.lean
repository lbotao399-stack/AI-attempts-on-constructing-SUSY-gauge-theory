import TwoCofactor.Kernel

/-! The opposite-chirality cofactor is the oriented vacuum times the odd part of the inverse on the complement, extended by zero on the kernel. -/
namespace XuGap.TwoCofactor
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01 ActualU2AdmittedSkew
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (m : ℝ) (f g v : Slot n → ℂ)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
local notation "J" => Equiv.symm (slotOrder n)
local notation "N" => slotCount n
local notation "A" => majoranaMatrix U m
local notation "W" => fieldWord U m 2
open ActualU2GWAlgebra ActualU2VacuumSign
open ActualU2SpinReality (chir_transpose chir_J_commute charge_eq)
open PairedCells (cell)
variable (even : Even n)
local notation "Γ" => chir (n:=n)
local notation "C" => charge (n:=n)
local notation "P" => cell U id 0
local notation "B" => majoranaMatrix U masslessTuning
local notation "Q" => 1 - cell U id 0 + chir * cell U id 0
variable (p : f ᵥ* chir = f) (q : g ᵥ* chir = -g)
local notation "Y" => fieldWord U masslessTuning 2
open ModeProduct (frame spectrum)
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "R" => cfc (fun x : ℝ => x⁻¹) (star (overlap U) * overlap U)
local notation "X" => star (overlap U) - star (overlap U) * overlap U

def opposite : Op n := R * X * star C

theorem inverse : R * L = 1 - P := by
  rw [ModeProduct.evaluate,ModeProduct.diagonalize,← PowerTrace.one (frame D),
    PairedCells.diagonal,PowerTrace.sub,PowerTrace.mul]
  refine congrArg (PowerTrace.along _) (funext fun i => ?_)
  by_cases h : d i = 0 <;> simp [h]

theorem solves : R * star D * star C * B = 1 - P := by
  rw [majoranaMatrix,massive_zero,mul_assoc _ (star C),← mul_assoc (star C),
    PowerTrace.charge_unitary,one_mul,mul_assoc,inverse]

include z

theorem charge_member : Γ * ((1-P) * star C) = ((1-P) * star C) * Γ := by
  rw [← mul_assoc,mul_sub,mul_one,commute β U z,mul_assoc _ _ Γ,← charge_star,
    ← mul_assoc (1-P),sub_mul 1 P Γ,one_mul]

include p q in
theorem reduce :
    f ⬝ᵥ (g ᵥ* (R * star D * star C)) = f ⬝ᵥ (g ᵥ* opposite U) := by
  have h : (g ᵥ* ((1-P)*star C)) ᵥ* Γ = -(g ᵥ* ((1-P)*star C)) := by
    rw [vecMul_vecMul,← charge_member β U z,← vecMul_vecMul,q,neg_vecMul]
  rw [opposite,mul_sub,inverse,sub_mul,vecMul_sub,dotProduct_sub,orthogonal f _ p h,sub_zero]

include even p q in
theorem opposite_word :
    Y ![f,g] = (f ⬝ᵥ (g ᵥ* opposite U)) * vacuum U masslessTuning := by
  have t := cofactor β U z masslessTuning f (g ᵥ* (R * star D * star C))
  rw [vecMul_vecMul,solves,reduce β U z f g p q] at t
  exact (remove β U z f g even p q).trans t

end

/-! On the supported configurations the odd overlap part interchanges the two Weyl spaces. Its row Gram matrix is G times one minus G. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2AdmittedSkew
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (m : ℝ) (f g v : Slot n → ℂ)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
local notation "J" => Equiv.symm (slotOrder n)
local notation "N" => slotCount n
local notation "A" => majoranaMatrix U m
local notation "W" => fieldWord U m 2
open ActualU2GWAlgebra ActualU2VacuumSign
open ActualU2SpinReality (chir_transpose chir_J_commute charge_eq)
open PairedCells (cell)
variable (even : Even n)
local notation "Γ" => chir (n:=n)
local notation "C" => charge (n:=n)
local notation "P" => cell U id 0
local notation "B" => majoranaMatrix U masslessTuning
local notation "Q" => 1 - cell U id 0 + chir * cell U id 0
variable (p : f ᵥ* chir = f) (q : g ᵥ* chir = -g)
local notation "Y" => fieldWord U masslessTuning 2
open ModeProduct (frame spectrum)
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "R" => cfc (fun x : ℝ => x⁻¹) (star (overlap U) * overlap U)
local notation "X" => star (overlap U) - star (overlap U) * overlap U

include z

theorem twice : D + star D = L + L := by
  rw [actual_overlap_circle β U z]
  module

theorem odd : Γ * X = -(X * Γ) := by
  have y : D - L = -(star D - L) := by
    rw [neg_sub,sub_eq_sub_iff_add_eq_add,twice β U z]
  rw [mul_sub,left_chir β U z,gram β U z,← sub_mul,y,neg_mul]

theorem exchange : Γ * opposite U = -(opposite U * Γ) := by
  rw [opposite,← mul_assoc,← mul_assoc,functions β U z,mul_assoc R Γ,
    odd β U z,mul_neg,neg_mul]
  simp only [mul_assoc,charge_star]

theorem odd_gram : X * star X = L - L*L := by
  have y : star L = L := by rw [star_mul,star_star]
  have t : star D * L = L * star D := by
    rw [mul_assoc (star D) D,← actual_overlap_normal β U z]
  rw [star_sub,star_star,y,sub_mul,mul_sub,mul_sub,t]
  calc
    _ = L - (L*D + L*star D) + L*L := by abel
    _ = _ := by rw [← mul_add,twice β U z,mul_add]; abel

omit z in
theorem real_inverse : star R = R := by
  rw [ModeProduct.evaluate]
  unfold PowerTrace.along
  rw [← map_star]
  congr 1
  ext i l
  by_cases e : i = l <;> simp [Matrix.star_apply,e,Ne.symm]

theorem covariance : opposite U * star (opposite U) = R * (L - L*L) * R := by
  rw [opposite,star_mul,star_mul,star_star,real_inverse,
    ← mul_assoc _ C, mul_assoc _ (star C),PowerTrace.charge_unitary,mul_one,
    ← mul_assoc, mul_assoc R X,odd_gram β U z]

end

/-! The squared row multiplier is exactly the inverse Gram eigenvalue minus one on the positive spectrum. The total inverse convention gives zero at the kernel. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2AdmittedSkew
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (m : ℝ) (f g v : Slot n → ℂ)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
local notation "J" => Equiv.symm (slotOrder n)
local notation "N" => slotCount n
local notation "A" => majoranaMatrix U m
local notation "W" => fieldWord U m 2
open ActualU2GWAlgebra ActualU2VacuumSign
open ActualU2SpinReality (chir_transpose chir_J_commute charge_eq)
open PairedCells (cell)
variable (even : Even n)
local notation "Γ" => chir (n:=n)
local notation "C" => charge (n:=n)
local notation "P" => cell U id 0
local notation "B" => majoranaMatrix U masslessTuning
local notation "Q" => 1 - cell U id 0 + chir * cell U id 0
variable (p : f ᵥ* chir = f) (q : g ᵥ* chir = -g)
local notation "Y" => fieldWord U masslessTuning 2
open ModeProduct (frame spectrum)
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "R" => cfc (fun x : ℝ => x⁻¹) (star (overlap U) * overlap U)
local notation "X" => star (overlap U) - star (overlap U) * overlap U

def ratio (x : ℝ) := x⁻¹ * (1-x)

theorem positive (i : Slot n) : 0 ≤ ratio (d i) :=
  mul_nonneg (inv_nonneg.mpr (ModeProduct.nonnegative D i))
    (sub_nonneg.mpr (ModeProduct.interval D (ModeProduct.dirac U) i))

theorem decreasing {x y : ℝ} (a : 0 < x) (b : x ≤ y) (c : y ≤ 1) :
    ratio y ≤ ratio x :=
  mul_le_mul (inv_anti₀ a b) (sub_le_sub_left b 1)
    (sub_nonneg.mpr c) (inv_nonneg.mpr a.le)

include z in
theorem spectrum : opposite U * star (opposite U) = cfc ratio L := by
  rw [covariance β U z,ModeProduct.evaluate,ModeProduct.evaluate,ModeProduct.diagonalize,
    PowerTrace.mul,PowerTrace.sub,PowerTrace.mul,PowerTrace.mul]
  refine congrArg (PowerTrace.along _) (funext fun i => ?_)
  by_cases e : d i = 0
  · simp [ratio,e]
  unfold ratio
  field_simp

include z in
theorem transport (w : ℝ → ℝ) :
    cfc w L * opposite U = opposite U * (cfc w L)ᵀ := by
  let H := cfc w L
  have a : Commute (star D) D := actual_overlap_normal β U z
  have l : H * R = R * H := by
    rw [show H=cfc w L from rfl,ModeProduct.evaluate,ModeProduct.evaluate,PowerTrace.mul,
      PowerTrace.mul]
    exact congrArg (PowerTrace.along _) (funext fun i => mul_comm _ _)
  have b : H * D = D * H := (ModeProduct.commute D a w).eq
  have u : H * star D = star D * H :=
    ((ModeProduct.hermitian D).isSelfAdjoint.commute_cfc
      (show Commute L (star D) from (Commute.refl _).mul_left a.symm) w).eq
  have e : H * X = X * H := by
    rw [mul_sub,sub_mul,u,← mul_assoc,u,mul_assoc,b,mul_assoc]
  have c : H * star C = star C * Hᵀ := by
    have y : Hᵀ * C = C * H := ModeProduct.bilinear D a _
      PowerTrace.charge_unitary (actual_overlap_charge_bilinear β U z) w
    have t : C * star C = 1 := _root_.mul_eq_one_comm.mp PowerTrace.charge_unitary
    calc
      _ = star C * (C * H) * star C := by rw [← mul_assoc,PowerTrace.charge_unitary,one_mul]
      _ = _ := by rw [← y,mul_assoc,mul_assoc,t,mul_one]
  change H * _ = _ * Hᵀ
  rw [opposite,← mul_assoc,← mul_assoc,l,mul_assoc R H,e,← mul_assoc,mul_assoc _ H,c]
  simp only [mul_assoc]

end

end
end XuGap.TwoCofactor
#print axioms XuGap.TwoCofactor.opposite
#print axioms XuGap.TwoCofactor.inverse
#print axioms XuGap.TwoCofactor.solves
#print axioms XuGap.TwoCofactor.charge_member
#print axioms XuGap.TwoCofactor.reduce
#print axioms XuGap.TwoCofactor.opposite_word
#print axioms XuGap.TwoCofactor.twice
#print axioms XuGap.TwoCofactor.odd
#print axioms XuGap.TwoCofactor.exchange
#print axioms XuGap.TwoCofactor.odd_gram
#print axioms XuGap.TwoCofactor.real_inverse
#print axioms XuGap.TwoCofactor.covariance
#print axioms XuGap.TwoCofactor.ratio
#print axioms XuGap.TwoCofactor.positive
#print axioms XuGap.TwoCofactor.decreasing
#print axioms XuGap.TwoCofactor.spectrum
#print axioms XuGap.TwoCofactor.transport
