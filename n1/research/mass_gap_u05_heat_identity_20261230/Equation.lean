import ThermalWords.ApplyRows

/-! The charge-weighted field equation on one ket induces the full ordered column law. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)
open XuGap.ActualU2SpinReality XuGap.ActualU2GWAlgebra
variable [NeZero n] {r : ℂ}
open XuGap.OriginalMeasure
variable {S : Op n} {K : A}

def evaluate (K : A) : A →ₗ[ℂ] ℂ where
  toFun T := F.vacuum (T*K)
  map_add' X Y := by simp [add_mul]
  map_smul' c X := by simp [smul_mul_assoc]

def Equation (S : Op n) (r : ℂ) (K : A) : Prop :=
   (fun i => (r⁻¹ • surplus F i) * K) = rows S (fun j => mixed F r j * K)

def enumerate {X : Type} (x : Slot n → X) := x ∘ (slotOrder n).symm

omit [NeZero n] in
theorem enumerate_rows (x : Slot n → A) (M : Op n) (j : Fin (slotCount n)) :
    compose (enumerate x) ((orderedMatrix M) j) = enumerate (rows M x) j := by
  simp only [compose,LinearMap.coe_mk,AddHom.coe_mk,enumerate,orderedMatrix,Function.comp_apply,rows]
  exact Equiv.sum_comp (slotOrder n).symm (fun i => M ((slotOrder n).symm j) i • x i)

omit [NeZero n] in
theorem equation_charge (e : Equation F S r K) (i : Slot n) :
    dual F r i * K = rows (charge * S) (mixed F r) i * K := by
  rw [rows_mul,← congrFun (rows_suffix charge (rows S (mixed F r)) K) i]
  conv_rhs =>
    arg 2
    rw [← rows_suffix,← e]
  simp [dual,rows,Finset.sum_mul,smul_mul_assoc]

theorem columns (h : Filled F occupation) (hr : r ≠ 0) (e : Equation F S r K) :
    Columns (orderedMatrix (charge * S)) (evaluate F K) (enumerate (mixed F r))
      (enumerate (dual F r)) := by
  refine ⟨fun i j => mixed_anti F h _ _ r,?_,?_,?_⟩
  · intro i j
    simpa only [enumerate,Function.comp_apply,Equiv.apply_eq_iff_eq,ac] using
      mixed_dual F h hr ((slotOrder n).symm i) ((slotOrder n).symm j)
  · intro j T
    change F.vacuum (dual F r _ * T * K) = 0
    rw [mul_assoc,dual_left F h]
  · intro j T
    rw [enumerate_rows]
    simp only [evaluate,LinearMap.coe_mk,AddHom.coe_mk,enumerate,Function.comp_apply,mul_assoc,
      equation_charge F e]

#print axioms ThermalWords.evaluate
#print axioms ThermalWords.Equation
#print axioms ThermalWords.enumerate
#print axioms ThermalWords.enumerate_rows
#print axioms ThermalWords.equation_charge
#print axioms ThermalWords.columns

end ThermalWords
end
