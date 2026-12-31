import ThermalWords.MassEquation
import PairedWords.Prepared

/-! The original finite CAR state can be inserted as a rank one projector to the right of the ket. -/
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
variable {n : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem act_projector (r : State Q) (i : Q) :
    act (r i) i * projectorAt r = 0 := by
  ext x y
  rw [act_mul]
  by_cases t : x i = r i
  · have ne : toggle i x ≠ r := by
      intro e
      have g := congrFun e i
      rw [toggle_same,t] at g
      cases h : r i <;> simp [h] at g
    simp [t,projectorAt,ne]
  · simp [t]

theorem read_corner (r : State Q) (T : Carrier Q) :
    (bitFermions r).vacuum (T * projectorAt r) = (bitFermions r).vacuum T := by
  change (T * projectorAt r) r r = T r r
  simp [Matrix.mul_apply,projectorAt]

theorem occupied (n : ℕ) :
    BaseState (bitFermions (occupation (n:=n))) (projectorAt occupation) := by
  rintro ⟨x,a,c⟩
  rw [active_col,smul_mul_assoc]
  have p := act_projector (occupation (n:=n)) (x,a,c)
  have q := act_projector (occupation (n:=n)) (x,partner a,c)
  have eq : occupation (x,partner a,c) = occupation (x,a,c) := by
    fin_cases a <;> rfl
  rw [eq] at q
  cases b : occupation (x,a,c)
  · rw [b] at p
    simpa only [Bool.false_eq_true,if_false,smul_zero] using
      congrArg (fun T => Complex.I • T) p
  · rw [b] at q
    rw [if_pos rfl,partner_create,smul_mul_assoc]
    change Complex.I • (_ • (act true _ * _)) = _
    rw [q,smul_zero,smul_zero]

theorem prepared_loaded (T : Carrier (Slot n)) (H : Op n) (u m : ℝ) :
    prepared T H u m =
      (bitFermions occupation).vacuum
        (T * loaded (bitFermions occupation) (projectorAt occupation) H u m) := by
  rw [prepared_eq,← read_corner]
  simp only [heat,loaded,seed,flow,mul_assoc]

#print axioms ThermalWords.act_projector
#print axioms ThermalWords.read_corner
#print axioms ThermalWords.occupied
#print axioms ThermalWords.prepared_loaded

end ThermalWords
end
