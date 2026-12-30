import ThermalWords.ChargedRows

/-! Split the physical field and its complementary part using the pinned spin coordinates. -/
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

omit [NeZero n] [CompleteSpace A] in
theorem partner_create (x : Site n) (a : Fin 4) (c : Fin 3) :
    partnerCreation F (x,a,c) = PairedWords.orientation a • F.creation (x,partner a,c) := by
  simp [partnerCreation,rows,J,liftSpin,spinJ_entry,Fintype.sum_prod_type,
    ite_smul,ite_and]

omit [NeZero n] [CompleteSpace A] in
theorem complete_col (i : Slot n) :
    col F true i = Complex.I • (F.removal i + partnerCreation F i) := by
  rcases i with ⟨x,a,c⟩
  simp [col,field,spinor,takeD,takeC,letter,partner_create]

omit [NeZero n] [CompleteSpace A] in
theorem active_col (i : Slot n) :
    col F false i =
      Complex.I • (if occupation i then partnerCreation F i else F.removal i) := by
  rcases i with ⟨x,a,c⟩
  by_cases e : a.val < 2 <;> simp [col,field,spinor,takeD,takeC,letter,partner_create,occupation,e]

omit [NeZero n] [CompleteSpace A] in
theorem quiet_col (i : Slot n) :
    surplus F i =
      Complex.I • (if occupation i then F.removal i else partnerCreation F i) := by
  rw [surplus,complete_col,active_col]
  split <;> simp [smul_add]

def BaseState (F : Fermions (Slot n) A) (V : A) := ∀ i, col F false i * V = 0

theorem starting {V : A} (h : Filled F occupation) (v : BaseState F V) (i : Slot n) :
    F.removal i * (exponential (initial F) * V) =
      partnerCreation F i * (exponential (initial F) * V) := by
  have e : col F false i * (exponential (initial F) * V) =
      surplus F i * (exponential (initial F) * V) := by
    have c : Commute (surplus F i) (exponential (initial F)) := (init_commute F h i).exp_right ℝ
    rw [← mul_assoc,move_X F h,← mul_assoc (surplus F i),c.eq,mul_assoc,mul_assoc,surplus,
      sub_mul,v i,sub_zero]
  rw [active_col,quiet_col,smul_mul_assoc,smul_mul_assoc] at e
  have q := (smul_right_injective _ Complex.I_ne_zero) e
  split at q
  · exact q.symm
  · exact q

#print axioms ThermalWords.partner_create
#print axioms ThermalWords.complete_col
#print axioms ThermalWords.active_col
#print axioms ThermalWords.quiet_col
#print axioms ThermalWords.BaseState
#print axioms ThermalWords.starting

end ThermalWords
end
