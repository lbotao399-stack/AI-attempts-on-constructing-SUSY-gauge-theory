import ThermalWords.ThermalTrace

/-! No phase or determinant root needs to be chosen at the starting point. -/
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
open XuGap.ActualU2SpinReality
variable {H : Op n}
variable [NeZero n] [CompleteSpace A]
variable {V K : A} {u : ℝ} {R : Op n}

omit [NeZero n] [CompleteSpace A] in
theorem initial_kills (h : Filled F occupation) (T : A) : F.vacuum (initial F * T) = 0 := by
  rw [initial_blocks F h]
  simp only [pairAll,pairBlock,Finset.sum_mul,sub_mul,map_sum,map_sub,mul_assoc,
    surplus_kills F h,sub_zero,Finset.sum_const_zero]

omit [NeZero n] in
theorem vacuum_start (h : Filled F occupation) (V : A) :
    F.vacuum (exponential (initial F) * V) = F.vacuum V := by
  let g (t : ℝ) := F.vacuum (flow (initial F) t * V)
  have d (t : ℝ) : HasDerivAt g 0 t := by
    have q := (F.vacuum.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      ((flow_derive' (initial F) t).mul_const V)
    simpa only [g,Function.comp_def,ContinuousLinearMap.coe_restrictScalars',
      mul_assoc,initial_kills F h] using q
  have t := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt)
    (fun x => (d x).deriv) 1 0
  simpa [g,flow_zero,flow,exponential] using t

omit [NeZero n] in
theorem logistic_zero (H : Op n) : Logistic H 0 ((1/2:ℂ) • 1) := by
  rw [Logistic,transfer,flow_zero,one_mul,Matrix.smul_mul,Matrix.one_mul,smul_add,
    ← add_smul,show (1/2:ℂ)+1/2 = 1 by norm_num,one_smul]

theorem equation_zero (h : Filled F occupation) (v : BaseState F V) (e : Hᵀ * J = J * H) :
    Equation F ((1/2:ℂ) • 1) 1 (seed F V H 0) := by
  have t : soft ((1/2:ℂ) • (1:Op n)) = (1/2:ℂ) • (1:Op n) := by
    simp [soft,smul_smul]
  have a := quiet_rows F (returned F h e v (logistic_zero H))
  rw [t] at a
  have b (i : Slot n) : mixed F 1 i = col F true i := by simp [mixed,surplus]
  simp only [Equation,inv_one,one_smul,b]
  exact a

#print axioms ThermalWords.initial_kills
#print axioms ThermalWords.vacuum_start
#print axioms ThermalWords.logistic_zero
#print axioms ThermalWords.equation_zero

end ThermalWords
end
