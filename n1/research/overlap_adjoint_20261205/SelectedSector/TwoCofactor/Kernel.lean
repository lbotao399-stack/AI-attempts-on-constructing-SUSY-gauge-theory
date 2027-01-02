import TwoCofactor.Field

/-! The grading commutes with the Gram functional calculus. On the kernel alone it defines a charge-preserving involution. -/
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

theorem charge_commute : Γ * C = C * Γ := by
  rw [charge_eq,mul_assoc,← mul_assoc Γ,Matrix.mul_neg,chir_J_commute,Matrix.neg_mul,
    Matrix.neg_mul,mul_assoc]

theorem charge_star : Γ * (star C) = (star C) * Γ := by
  have h := congrArg star (charge_commute (n:=n))
  rwa [star_mul,star_mul,actual_chir_star,eq_comm] at h

include z

theorem right_chir : Γ * D = star D * Γ := by
  rw [actual_overlap_star β U z,mul_assoc,actual_chir_sq,mul_one]

theorem left_chir : Γ * star D = D * Γ := by
  rw [actual_overlap_star β U z,← mul_assoc,← mul_assoc,actual_chir_sq,one_mul]

theorem gram : Γ * L = L * Γ := by
  rw [← mul_assoc,left_chir β U z,mul_assoc,right_chir β U z,← mul_assoc,
    ← actual_overlap_normal β U z]

theorem functions (p : ℝ → ℝ) : Γ * cfc p L = cfc p L * Γ := by
  exact ((ModeProduct.hermitian D).isSelfAdjoint.commute_cfc
    (show Commute L Γ from (gram β U z).symm) p).eq.symm

theorem commute : Γ * P = P * Γ := functions β U z _

theorem transpose : (Q)ᵀ * C = C * Q := by
  have e : (P)ᵀ * C = C * P := ModeProduct.bilinear D (actual_overlap_normal β U z)
    _ PowerTrace.charge_unitary (actual_overlap_charge_bilinear β U z) _
  rw [transpose_add,transpose_sub,transpose_one,transpose_mul,chir_transpose,
    add_mul,sub_mul,one_mul,mul_add,mul_sub,mul_one,e,mul_assoc,charge_commute,
    ← mul_assoc,e,mul_assoc,commute β U z]

end

/-! Reflect only the negative-chirality kernel. Both the charge form and the original massless Majorana form are unchanged. -/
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

include z

theorem components :
    (1-P)*(Γ*P) = 0 ∧ (Γ*P)*(1-P) = 0 ∧ (Γ*P)*(Γ*P) = P := by
  refine ⟨?_,?_,?_⟩
  · rw [sub_mul,one_mul,← mul_assoc,← commute β U z,mul_assoc,PairedCells.projector,sub_self]
  · rw [mul_sub,mul_one,mul_assoc,PairedCells.projector,sub_self]
  rw [mul_assoc,← mul_assoc P,← commute β U z,mul_assoc Γ P,PairedCells.projector,
    ← mul_assoc,actual_chir_sq,one_mul]

theorem square : Q * Q = 1 := by
  obtain ⟨a,b,c⟩ := components β U z
  rw [add_mul,mul_add,mul_add,a,b,c,add_zero,zero_add,sub_mul,one_mul,mul_sub,
    mul_one,PairedCells.projector,sub_self,sub_zero,sub_add_cancel]

theorem charge_form : (Q)ᵀ * C * Q = C := by
  rw [transpose β U z,mul_assoc,square β U z,mul_one]

theorem form_zero : (Q)ᵀ * B * Q = B := by
  have a : D * Q = D := by
    rw [mul_add,mul_sub,mul_one,KernelOrder.kill,commute β U z,← mul_assoc,
      KernelOrder.kill,zero_mul,sub_zero,add_zero]
  have y : B * Q = B := by rw [majoranaMatrix,massive_zero,mul_assoc,a]
  have t := congrArg Matrix.transpose y
  rw [transpose_mul,actual_majorana_skew β U z,mul_neg,neg_inj] at t
  rw [t,y]

include even

theorem oriented : (orderedMatrix Q).det = 1 := by
  have h := pf_congr_even (slotCount_even n) (orderedMatrix C) (orderedMatrix Q)
  rw [← ordered_transpose,← ordered_mul,← ordered_mul,charge_form β U z,
    RelativeWord.orientation n even,mul_one] at h
  exact h.symm

theorem fixed (F : Fin 2 → Slot n → ℂ) :
    fieldWord U masslessTuning 2 (fun i => F i ᵥ* Q) =
      fieldWord U masslessTuning 2 F := by
  have y := RelativeWord.all_degrees (orderedMatrix B) (orderedMatrix Q)
    (fun i j => F i ((slotOrder n).symm j))
  rw [← ordered_transpose,← ordered_mul,← ordered_mul,form_zero β U z,
    oriented β U z even,one_mul] at y
  refine Eq.trans ?_ y
  unfold fieldWord
  congr 1
  funext i l
  exact congrFun (NestedWindows.row (F i) Q).symm l

end

/-! A positive Weyl row and a negative Weyl kernel row cannot give a nonzero undivided word. This conclusion uses no exclusion of singular fields. -/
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

theorem orthogonal (p : f ᵥ* chir = f) (q : g ᵥ* chir = -g) : f ⬝ᵥ g = 0 := by
  have a := dotProduct_mulVec f Γ g
  rw [← vecMul_transpose,chir_transpose,q,p,dotProduct_neg] at a
  exact neg_eq_self.mp a

include p in
theorem keep : f ᵥ* Q = f := by
  rw [vecMul_add,vecMul_sub,vecMul_one,← vecMul_vecMul,p,sub_add_cancel]

include z q in
theorem flip : (g ᵥ* P) ᵥ* Q = -(g ᵥ* P) := by
  rw [vecMul_add,vecMul_sub,vecMul_one,vecMul_vecMul,PairedCells.projector,sub_self,
    zero_add,commute β U z,← vecMul_vecMul,vecMul_vecMul g P P,PairedCells.projector,
    vecMul_vecMul,← commute β U z,← vecMul_vecMul,q,neg_vecMul]

include z even p q

theorem kernel : Y ![f,g ᵥ* P] = 0 := by
  have t := fixed β U z even ![f,g ᵥ* P]
  have y : (fun i => ![f,g ᵥ* P] i ᵥ* Q) =
      (fun i => ![(1:ℂ),-1] i • ![f,g ᵥ* P] i) := by
    funext i
    fin_cases i <;> simp [keep U f p,flip β U z g q]
  rw [y,MeasurableMaximum.scale,Fin.prod_univ_two] at t
  apply neg_eq_self.mp
  simpa using t

theorem remove :
    Y ![f,g] = Y ![f,g ᵥ* (1-P)] := by
  have t := add U masslessTuning f (g ᵥ* (1-P)) (g ᵥ* P) 1
  rwa [one_smul,← vecMul_add,sub_add_cancel,vecMul_one,kernel β U z f g even p q,
    mul_zero,add_zero] at t

end

end
end XuGap.TwoCofactor
#print axioms XuGap.TwoCofactor.charge_commute
#print axioms XuGap.TwoCofactor.charge_star
#print axioms XuGap.TwoCofactor.right_chir
#print axioms XuGap.TwoCofactor.left_chir
#print axioms XuGap.TwoCofactor.gram
#print axioms XuGap.TwoCofactor.functions
#print axioms XuGap.TwoCofactor.commute
#print axioms XuGap.TwoCofactor.transpose
#print axioms XuGap.TwoCofactor.components
#print axioms XuGap.TwoCofactor.square
#print axioms XuGap.TwoCofactor.charge_form
#print axioms XuGap.TwoCofactor.form_zero
#print axioms XuGap.TwoCofactor.oriented
#print axioms XuGap.TwoCofactor.fixed
#print axioms XuGap.TwoCofactor.orthogonal
#print axioms XuGap.TwoCofactor.keep
#print axioms XuGap.TwoCofactor.flip
#print axioms XuGap.TwoCofactor.kernel
#print axioms XuGap.TwoCofactor.remove
