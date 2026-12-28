import XuGap.ActualWindowTimeDerivative
import XuGap.ActualWindowAdGap
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (S : JointSpectrum H)

def actualWindowWave (e : ℝ) (j : ℕ) (x : Momentum) : H→L[ℂ] H :=
  S.move (e⁻¹ • x)*actualEnergyWindow S e j

theorem actualWindowWave_cont (e : ℝ) (he : 0≤e) (j : ℕ) :
    Continuous (actualWindowWave S e j) := by
  unfold actualWindowWave
  rw [actualEnergyWindow_eq S e he j]
  by_cases hj : j=0
  · rw [if_pos hj,sub_zero]
    exact (S.bandWave_cont (by positivity : 0≤e*((j:ℝ)+2))).comp
      (show Continuous (fun x : Momentum=>e⁻¹ • x) from continuous_const.smul continuous_id)
  · rw [if_neg hj]
    simp_rw [mul_sub]
    exact ((S.bandWave_cont (by positivity : 0≤e*((j:ℝ)+2))).comp
      (show Continuous (fun x : Momentum=>e⁻¹ • x) from continuous_const.smul continuous_id)).sub
      ((S.bandWave_cont (by positivity : 0≤e*j)).comp (show Continuous (fun x : Momentum=>e⁻¹ • x) from continuous_const.smul continuous_id))

theorem actualWindowWave_contract (e : ℝ) (j : ℕ) (x : Momentum) :
    ‖actualWindowWave S e j x‖≤1 := by
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (S.move_contract _)).trans
    (actualEnergyWindow_contract S e j))

theorem actualWindowWave_commute (e : ℝ) (j : ℕ) (x : Momentum) :
    Commute (S.move (e⁻¹ • x)) (S.read (actualWindowEnergyCap e j)) := by
  change S.read _ * S.read _ = S.read _ * S.read _
  rw [← S.mul (translationWave_bounded _) (actualWindowEnergyCap_bounded _ _),
    ← S.mul (actualWindowEnergyCap_bounded _ _) (translationWave_bounded _)]
  exact congrArg S.read (funext fun _=>mul_comm _ _)

theorem actualWindowWave_direction (e : ℝ) (he : 0<e) (j : ℕ) (x : Momentum) :
    HasLineDerivAt ℝ (actualWindowWave S e j)
      (Complex.I • (S.read (actualWindowEnergyCap e j)*actualWindowWave S e j x)) x (axis 0) := by
  have h := (actualWindowTime_derivative S e he j).const_mul (S.move (e⁻¹ • x))
  unfold HasLineDerivAt
  have heq (t : ℝ) : actualWindowWave S e j (x+t • axis 0) =
      S.move (e⁻¹ • x)*actualWindowTime S e j t := by
    unfold actualWindowWave actualWindowTime
    rw [smul_add,S.move_add,smul_smul,mul_assoc]
    rfl
  simp only [heq]
  convert h using 1
  simp only [actualWindowWave,mul_smul_comm,mul_assoc]
  rw [← mul_assoc,← (actualWindowWave_commute S e j x).eq,mul_assoc]

theorem actualWindowWave_direction_negative (e : ℝ) (he : 0<e) (j : ℕ) (x : Momentum) :
    HasLineDerivAt ℝ (fun y=>actualWindowWave S e j (-y))
      (-Complex.I • (actualWindowWave S e j (-x)*S.read (actualWindowEnergyCap e j))) x (axis 0) := by
  have h := (actualWindowWave_direction S e he j (-x)).smul (-1)
  unfold HasLineDerivAt at h ⊢
  have h' : (fun t:ℝ=>actualWindowWave S e j (-(x+t • axis 0))) =
      fun t : ℝ => actualWindowWave S e j (-x+t • ((-1:ℝ) • axis 0)) := by
    funext t
    congr 1
    rw [neg_add,smul_smul,mul_neg,mul_one,neg_smul]
  rw [h']
  convert h using 1
  have hc : Commute (S.read (actualWindowEnergyCap e j)) (actualWindowWave S e j (-x)) := by
    unfold actualWindowWave
    apply (actualWindowWave_commute S e j (-x)).symm.mul_right
    change S.read _ * S.read _ = S.read _ * S.read _
    rw [← S.mul (actualWindowEnergyCap_bounded _ _) (actualEnergyWindowSymbol_bounded _ _),
      ← S.mul (actualEnergyWindowSymbol_bounded _ _) (actualWindowEnergyCap_bounded _ _)]
    exact congrArg S.read (funext fun _=>mul_comm _ _)
  rw [hc.eq,neg_one_smul,neg_smul]

#print axioms XuGap.actualWindowWave_direction_negative
#print axioms XuGap.actualWindowWave_cont
#print axioms XuGap.actualWindowWave_contract
#print axioms XuGap.actualWindowWave_commute
#print axioms XuGap.actualWindowWave_direction
end XuGap
