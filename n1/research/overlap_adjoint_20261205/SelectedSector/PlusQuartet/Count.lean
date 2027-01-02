import ChiralQuartet.Exact

/-! Charge-pair order, decomposition of the full spin trace, and the positive block of the kernel projector. -/
namespace XuGap.PlusQuartet
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
open ChiralQuartet (slot unitRow overlapSquare minor)
open WeylMaximum (weyl)
open KernelOrder (nullity)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
local notation "J" => Site n × Fin 3
local notation "E" => weyl n 0
local notation "Γ" => chir (n:=n)
local notation "d" => ChiralQuartet.diagonal U
variable (i j : Site n × Fin 3)
local notation "w" => ∑ i, d i
local notation "ρ" => KernelOrder.density β U 2

omit [NeZero n] in
theorem decompose {A : Type} [AddCommMonoid A] (y : Slot n → A) :
    (∑ l, y l) =
      ∑ i : J, (y (slot i 0) + y (slot i 1) + y (slot i 2) + y (slot i 3)) := by
  simp only [Fintype.sum_prod_type,slot,Finset.sum_add_distrib,Fin.sum_univ_four]

omit [NeZero n] in
theorem minus (r : Fin 4) (a : r = 2 ∨ r = 3) :
    unitRow i r ᵥ* E = 0 := by
  have b : unitRow i r ᵥ* Γ = -unitRow i r := by
    rw [unitRow,single_vecMul,one_smul]
    funext ⟨y,t,l⟩
    rcases a with rfl | rfl <;> fin_cases t <;>
      simp [row,chir,liftSpin,gradingSpin,slot,Pi.single_apply,eq_comm]
    all_goals split <;> simp
  simp only [weyl,if_true,vecMul_smul,vecMul_add,vecMul_one,b,add_neg_cancel,smul_zero]

omit [NeZero n] in
theorem row (M : Op n) (r : Fin 4) (x : Slot n) :
    (E*M) (slot i r) x =
    if r = 0 ∨ r = 1 then M (slot i r) x else 0 := by
  have e (A : Op n) : A (slot i r) x = (unitRow i r ᵥ* A) x := by
    rw [unitRow,single_vecMul,one_smul]
    rfl
  rw [e (E*M),← vecMul_vecMul]
  split
  · rw [ChiralQuartet.positive i r ‹_›,← e M]
  rw [minus i r (by omega),zero_vecMul,Pi.zero_apply]

include z

theorem commute : E * P = P * E := by
  simp only [weyl,if_true,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,one_mul,mul_one,
    TwoCofactor.commute β U z]

theorem square : (E * P)*(E * P) = E * P := by
  rw [← mul_assoc,mul_assoc E P,← commute β U z,← mul_assoc E E,
    WeylMaximum.mul,mul_assoc,PairedCells.projector]

theorem trace : Matrix.trace (E * P) = (2:ℂ) * ((w : ℝ):ℂ) := by
  rw [Matrix.trace,Complex.ofReal_sum,Finset.mul_sum,decompose]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Matrix.diag_apply,row,ChiralQuartet.diagonal_cast,ChiralQuartet.same β U z x x,two_mul]

end

/-! Sum over the two spins of every positive charge pair. Idempotence fixes the marginal and the total mass of the minors. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
open ChiralQuartet (slot unitRow overlapSquare minor)
open WeylMaximum (weyl)
open KernelOrder (nullity)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
local notation "J" => Site n × Fin 3
local notation "E" => weyl n 0
local notation "Γ" => chir (n:=n)
local notation "d" => ChiralQuartet.diagonal U
variable (i j : Site n × Fin 3)
local notation "w" => ∑ i, d i
local notation "ρ" => KernelOrder.density β U 2

include z

theorem mixed (r : Fin 4) (a : r = 2 ∨ r = 3) :
    P (slot i 0) (slot j r) = 0 := by
  have h : star (E * P) = E * P := by
    rw [star_mul,WeylMaximum.self,PairedCells.self_adjoint,commute β U z]
  have b := congrArg (fun M : Op n => M (slot i 0) (slot j r)) h
  have q : ¬ (r = 0 ∨ r = 1) := by omega
  simpa [Matrix.star_apply,row,q] using b.symm

theorem norm_sum : (∑ j, overlapSquare U j i) = d i := by
  rw [ChiralQuartet.diagonal_norm,OrderedBound.length_sq,decompose]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = ‖P (slot i 0) (slot j 0)‖^2 + ‖P (slot i 0) (slot j 1)‖^2 +
    ‖P (slot i 0) (slot j 2)‖^2 + ‖P (slot i 0) (slot j 3)‖^2
  rw [mixed β U z i j 2 (Or.inl rfl),mixed β U z i j 3 (Or.inr rfl)]
  simp [overlapSquare]

theorem marginal : (∑ j, minor U i j) = d i * (w - 1) := by
  simp_rw [fun j => ChiralQuartet.symm β U z i j,minor]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,norm_sum β U z]
  ring

theorem total : (∑ i, ∑ j, minor U i j) = w * (w - 1) := by
  simp_rw [marginal β U z]
  rw [Finset.sum_mul]

end

/-! The sum of positive diagonal entries counts one copy of each charge pair. This is half the positive chiral kernel dimension of the same regulated field. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
open ChiralQuartet (slot unitRow overlapSquare minor)
open WeylMaximum (weyl)
open KernelOrder (nullity)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
local notation "J" => Site n × Fin 3
local notation "E" => weyl n 0
local notation "Γ" => chir (n:=n)
local notation "d" => ChiralQuartet.diagonal U
variable (i j : Site n × Fin 3)
local notation "w" => ∑ i, d i
local notation "ρ" => KernelOrder.density β U 2
open OriginalMeasure (plusModes minusModes indexValue count_chiral)
open Module (finrank)

omit [NeZero n] in
theorem fixed (v : Slot n → ℂ) : E *ᵥ v = v ↔ Γ *ᵥ v = v := by
  simp only [weyl,if_true,Matrix.smul_mulVec,add_mulVec,one_mulVec]
  constructor
  · intro h
    have a := congrArg (fun t => (2:ℂ) • t) h
    simp only [smul_smul,show (2:ℂ)*(1/2)=1 by norm_num,one_smul,two_smul] at a
    exact add_left_cancel a
  intro h
  rw [h]
  module

include z

theorem range :
    LinearMap.range (E * P).mulVecLin = LinearMap.ker (D).mulVecLin ⊓
      LinearMap.ker (1 - Γ).mulVecLin := by
  ext v
  rw [Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,
    sub_mulVec,one_mulVec,sub_eq_zero]
  constructor
  · rintro ⟨a,rfl⟩
    simp only [mulVecLin_apply,mulVec_mulVec]
    constructor
    · rw [commute β U z,← mul_assoc,KernelOrder.kill,zero_mul,zero_mulVec]
    symm
    rw [← mulVec_mulVec,← fixed,mulVec_mulVec,← mul_assoc E E,WeylMaximum.mul]
  rintro ⟨h,q⟩
  have y : P *ᵥ v = v := by
    have b : v ∈ LinearMap.range (P).mulVecLin := by
      rw [AdjointIndex.range,LinearMap.mem_ker,mulVecLin_apply]
      exact h
    obtain ⟨a,ha⟩ := b
    rw [← ha,mulVecLin_apply,mulVec_mulVec,PairedCells.projector]
  exact ⟨v,by rw [mulVecLin_apply,← mulVec_mulVec,y,fixed,← q]⟩

omit z [NeZero n] in
theorem count (r : ActualU1FiniteRegulator) (A : r.gaugeConfig)
    (a : gaugeDensity r.beta A ≠ 0) :
    2 * (∑ j, ChiralQuartet.diagonal A j) = (finrank ℂ (plusModes r A) : ℝ) := by
  have t := trace r.beta A a
  rw [OriginalMeasure.trace_projection _ (square r.beta A a),range r.beta A a] at t
  rw [OriginalMeasure.plusModes,fixed_massless_literal]
  exact_mod_cast t.symm

end

end
end XuGap.PlusQuartet
#print axioms XuGap.PlusQuartet.decompose
#print axioms XuGap.PlusQuartet.minus
#print axioms XuGap.PlusQuartet.row
#print axioms XuGap.PlusQuartet.commute
#print axioms XuGap.PlusQuartet.square
#print axioms XuGap.PlusQuartet.trace
#print axioms XuGap.PlusQuartet.mixed
#print axioms XuGap.PlusQuartet.norm_sum
#print axioms XuGap.PlusQuartet.marginal
#print axioms XuGap.PlusQuartet.total
#print axioms XuGap.PlusQuartet.fixed
#print axioms XuGap.PlusQuartet.range
#print axioms XuGap.PlusQuartet.count
