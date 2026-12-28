import HeatField

/-!
# The field and its local subtraction on every cut and after time smearing
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

open Compose
open Continuum (Ops Point Sector Motion PointFamily Generators Fields Charges hookTests)
variable {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {O : Set Spacetime} {A B U : Ops D} {p i : Bool}

open Continuum (Chart)
variable {ρ : ℝ} {X Y : ℝ → H →L[ℂ] H}

def heatCombine (A B : Point s) (c : ℂ) : Point s where
  form := A.form + c • B.form
  order := max A.order B.order
  cost := A.cost + ‖c‖ * B.cost
  nonneg := add_nonneg A.nonneg (mul_nonneg (norm_nonneg _) B.nonneg)
  poly e he u v hu hv := by
    change ‖A.form u v + c • B.form u v‖ ≤ _
    have h (V : Point s) (k : V.order ≤ max A.order B.order) :
        ‖V.form u v‖ ≤ V.cost * (1+e)^(max A.order B.order) * ‖u‖ * ‖v‖ := by
      exact (V.poly e he u v hu hv).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith) k) V.nonneg) (norm_nonneg _)) (norm_nonneg _))
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    refine (add_le_add (h A (le_max_left _ _))
      (mul_le_mul_of_nonneg_left (h B (le_max_right _ _)) (norm_nonneg c))).trans_eq ?_
    ring

theorem heat_combine_block (A B : Point s) (c : ℂ) {d : ℝ} (hd : 0 < d) :
    (heatCombine A B c).block d = A.block d + c • B.block d := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,inner_add_right,
    inner_smul_right,Point.matrix _ hd,A.matrix hd,B.matrix hd]
  rfl

theorem heat_combine_smear (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (A B : Point s) (c : ℂ) (f : TimeTest) :
    lineOperator g pos (heatCombine A B c) f 0 =
      lineOperator g pos A f 0 + c • lineOperator g pos B f 0 := by
  have h (u v : D) :
      (heatCombine A B c).regular.form u v = A.regular.form u v + c * B.regular.form u v :=
    tendsto_nhds_unique ((heatCombine A B c).partial_limit u v)
      ((A.partial_limit u v).add ((B.partial_limit u v).const_mul c))
  let a := Chart.line 0
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪u,a.smear g pos (heatCombine A B c) f v⟫_ℂ =
    ⟪u,a.smear g pos A f v + c • a.smear g pos B f v⟫_ℂ
  rw [inner_add_right,inner_smul_right,Chart.weak,Chart.weak,Chart.weak,← integral_const_mul,
    ← integral_add (a.weak_integrable m A f u v) ((a.weak_integrable m B f u v).const_mul c)]
  apply integral_congr_ae
  filter_upwards with t
  rw [h,mul_add,mul_left_comm (f t) c]

theorem heat_combine (h : heatField P q p ρ X) (k : heatField P q p ρ Y) (c : ℂ) :
    heatField P q p ρ (fun d => X d + c • Y d) := by
  obtain ⟨A,e,u⟩ := h
  obtain ⟨B,e',v⟩ := k
  refine ⟨heatCombine A B c,fun d hd => ?_,fun r R hr hR f hf => ?_⟩
  · dsimp only
    rw [heat_combine_block _ _ _ hd,e d hd,e' d hd]
  rw [heat_combine_smear]
  exact heatAt_add (u r R hr hR f hf) (heatAt_scaled (v r R hr hR f hf) c)

theorem heat_subtract (h : heatField P q p ρ X) (k : heatField P q p ρ Y) :
    heatField P q p ρ (fun d => X d - Y d) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using heat_combine h k (-1)

#print axioms XuGap.EnergyUnits.heat_combine_block
#print axioms XuGap.EnergyUnits.heat_combine_smear
#print axioms XuGap.EnergyUnits.heat_combine
#print axioms XuGap.EnergyUnits.heat_subtract

end EnergyUnits
end XuGap
