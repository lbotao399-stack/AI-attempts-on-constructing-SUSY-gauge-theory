import XuGap.ActualSpectralPowerCore
import XuGap.GraphPower
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)

def actualCutMap (l : ℝ) : Module.End ℂ T.resolution.smooth where
  toFun x := ⟨T.cut l x,T.cut_smooth _ _⟩
  map_add' _x _y := Subtype.ext (map_add _ _ _)
  map_smul' _c _x := Subtype.ext (map_smul _ _ _)

omit [CompleteSpace H] in
theorem actualCutMap_contract (l : ℝ) (x : T.resolution.smooth) :
    ‖actualCutMap T l x‖ ≤ ‖x‖ := (T.cut_band l).apply x

theorem actualN_cut_commute (l : ℝ) (hl : 0 ≤ l) :
    Commute (actualN T) (actualCutMap T l) := by
  unfold Commute SemiconjBy
  ext x
  change ((actualCutMap T l x:H)+(actualEnergyGenerator T (actualCutMap T l x):H)) =
    T.cut l ((x:H)+(actualEnergyGenerator T x:H))
  rw [map_add]
  have h := T.reduce (actualEnergyGenerator T) (fun e _ x => actualEnergyGenerator_cut T e x) l hl x
  exact congrArg₂ (·+·) rfl h.symm

theorem actualN_norm_H_bound (x : T.resolution.smooth) :
    ‖actualEnergyGenerator T x‖ ≤ 2*‖actualN T x‖ := by
  have heq : actualEnergyGenerator T x = actualN T x-x := by
    unfold actualN
    rw [LinearMap.add_apply,Module.End.one_apply,add_comm,add_sub_cancel_right]
  rw [heq]
  exact (norm_sub_le _ _).trans (by linarith [actualN_grows T x])

theorem actualCutMap_tail (l : ℝ) (hl : 0 < l) (x : T.resolution.smooth) :
    ‖x-actualCutMap T l x‖ ≤ (4/l)*‖actualN T x‖ := by
  have h := (actualEnergyCut T).high l hl.le x
  have hh : ‖(actualEnergyGenerator T x:H)-T.cut l (actualEnergyGenerator T x)‖ ≤
      4*‖actualN T x‖ :=
    (norm_sub_le _ _).trans (by
      have h1 := actualN_norm_H_bound T x
      change ‖(actualEnergyGenerator T x:H)‖ ≤ 2*‖actualN T x‖ at h1
      have h2 := actualCutMap_contract T l (actualEnergyGenerator T x)
      change ‖T.cut l (actualEnergyGenerator T x)‖ ≤ ‖(actualEnergyGenerator T x:H)‖ at h2
      linarith)
  have h' : l*‖x-actualCutMap T l x‖ ≤ 4*‖actualN T x‖ := h.trans hh
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  simpa [mul_comm,mul_left_comm] using h'

theorem actualCutMap_pow_commute (l : ℝ) (hl : 0 ≤ l) (m : ℕ) :
    Commute ((actualN T)^m) (actualCutMap T l) := (actualN_cut_commute T l hl).pow_left m

theorem actualCutMap_weighted_tail (l : ℝ) (hl : 0 < l) (m : ℕ) (x : T.resolution.smooth) :
    ‖((actualN T)^m) (x-actualCutMap T l x)‖ ≤ (4/l)*‖((actualN T)^(m+1)) x‖ := by
  rw [map_sub]
  have h := DFunLike.congr_fun (actualCutMap_pow_commute T l hl.le m).eq x
  change ((actualN T)^m) (actualCutMap T l x) = actualCutMap T l (((actualN T)^m) x) at h
  rw [h,pow_succ',Module.End.mul_apply]
  exact actualCutMap_tail T l hl (((actualN T)^m) x)

theorem actualEnergyRegular_cutoff_tail (A : Module.End ℂ T.resolution.smooth)
    (h : EnergyRegular (actualN T) A) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℝ), 0 < l → ∀ x : T.resolution.smooth,
      ‖((actualN T)^m) (A x-actualCutMap T l (A (actualCutMap T l x)))‖ ≤
        (C/l)*‖((actualN T)^(m+2)) x‖ := by
  obtain ⟨C,hC,h1⟩ := h.control (actualPowerCore T) (m+1)
  obtain ⟨D,hD,h2⟩ := h.control (actualPowerCore T) m
  refine ⟨4*(C+D),by positivity,fun l hl x => ?_⟩
  let P := actualCutMap T l
  have hp : ((actualN T)^m) (P (A (x-P x))) = P (((actualN T)^m) (A (x-P x))) :=
    DFunLike.congr_fun (actualCutMap_pow_commute T l hl.le m).eq _
  have heq : A x-P (A (P x)) = (A x-P (A x))+P (A (x-P x)) := by
    rw [map_sub,map_sub]
    abel
  change ‖((actualN T)^m) (A x-P (A (P x)))‖ ≤ _
  rw [heq,map_add,hp]
  refine (norm_add_le _ _).trans ?_
  have hA : ‖((actualN T)^m) (A x-P (A x))‖ ≤ (4/l)*(C*‖((actualN T)^(m+2)) x‖) :=
    (actualCutMap_weighted_tail T l hl m (A x)).trans
      (mul_le_mul_of_nonneg_left (h1 x) (by positivity))
  have hB : ‖P (((actualN T)^m) (A (x-P x)))‖ ≤ D*((4/l)*‖((actualN T)^(m+2)) x‖) :=
    (actualCutMap_contract T l _).trans ((h2 _).trans
      (mul_le_mul_of_nonneg_left (actualCutMap_weighted_tail T l hl (m+1) x) hD))
  exact (add_le_add hA hB).trans_eq (by ring)

#print axioms XuGap.actualCutMap_contract
#print axioms XuGap.actualN_cut_commute
#print axioms XuGap.actualN_norm_H_bound
#print axioms XuGap.actualCutMap_tail
#print axioms XuGap.actualCutMap_pow_commute
#print axioms XuGap.actualCutMap_weighted_tail
#print axioms XuGap.actualEnergyRegular_cutoff_tail
end XuGap
