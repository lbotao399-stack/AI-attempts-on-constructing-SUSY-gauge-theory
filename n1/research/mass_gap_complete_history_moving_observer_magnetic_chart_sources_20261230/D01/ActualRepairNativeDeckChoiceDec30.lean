import XuGap.ActualRepairChosenDeckChartDec30
import XuGap.ActualStationaryNativeColorDeck948

namespace XuGap.ActualRepairNativeDeckChoiceDec30
noncomputable section
open XuGap.ActualSU2HaarU01
open XuGap.ActualRepairCenterChartDec30
open XuGap.ActualRepairOddSignDec30
open XuGap.ActualRepairDeckChartDec30
open XuGap.NativePTransitions947
open XuGap.ActualStationaryNativeColorDeck948

theorem center_eq_native : centerMinus = centerSU := by
  apply mat_injective
  rw [center_mat]
  exact center_fund.symm

theorem center_zpow_cases (p : ℤ) : centerMinus ^ p = 1 ∨ centerMinus ^ p = centerMinus := by
  have hp : p = 2*(p/2) + p%2 := by omega
  rw [hp,zpow_add,zpow_mul]
  have h2 : centerMinus ^ (2:ℤ) = 1 := by
    change centerMinus ^ (2:ℕ) = 1
    simpa [pow_two] using center_sq
  rw [h2,one_zpow,one_mul]
  have hm : p%2=0 ∨ p%2=1 := by omega
  -- The rewriting of hp above keeps the remainders of its original RHS.
  rcases hm with hm|hm
  · rw [hm,zpow_zero]
    exact Or.inl rfl
  · rw [hm,zpow_one]
    exact Or.inr rfl

theorem native_right_lift (g : G) (k l : Shift) :
    g * (gammaSU (k+l))⁻¹ =
      (centerMinus ^ (l 0*k 1)) * g * (gammaSU k)⁻¹ * (gammaSU l)⁻¹ := by
  let z : G := centerMinus ^ (l 0*k 1)
  have hz : z=1 ∨ z=centerMinus := center_zpow_cases _
  have hzg : z*z=1 := by
    rcases hz with h|h <;> rw [h] <;> simp [center_sq]
  have hh := gamma_center_product l k
  rw [←center_eq_native, add_comm l k] at hh
  change gammaSU l * gammaSU k = z * gammaSU (k+l) at hh
  have hprod : gammaSU (k+l) = z * gammaSU l * gammaSU k := by
    calc
      _ = (z*z)*gammaSU (k+l) := by rw [hzg,one_mul]
      _ = z*(z*gammaSU (k+l)) := by rw [mul_assoc]
      _ = z*(gammaSU l*gammaSU k) := by rw [←hh]
      _ = _ := by group
  exact right_lift_transition g (gammaSU k) (gammaSU l) (gammaSU (k+l)) z hz hprod

universe u v
variable {V : Type u} {E : V → V → Type v}

/-- Actual magnetic gamma and one physical site frame, with the true
projective sign per lift; the chosen local sign chart cancels every
such sign when the complete cell's repair is restored. -/
theorem native_repaired_lift (U : EdgeField E) (g : V → G)
    (k : V → Shift) (l : Shift) {r : V}
    (paths : ∀ x, Route E r x) (F : EdgeField E → EdgeField E) :
    let gLift := fun x => g x * (gammaSU (k x))⁻¹
    let gShift := fun x => g x * (gammaSU (k x+l))⁻¹
    XuGap.ActualRepairCenterChartDec30.gauge (restoreRepair F selector (XuGap.ActualRepairCenterChartDec30.gauge (deckConj U (gammaSU l)) gShift)
      paths) (fun x => (gShift x)⁻¹) =
    deckConj (XuGap.ActualRepairCenterChartDec30.gauge (restoreRepair F selector (XuGap.ActualRepairCenterChartDec30.gauge U gLift) paths)
      (fun x => (gLift x)⁻¹)) (gammaSU l) := by
  dsimp
  let z : V → G := fun x => centerMinus ^ (l 0*(k x) 1)
  let gLift : V → G := fun x => g x * (gammaSU (k x))⁻¹
  have hh : (fun x => g x * (gammaSU (k x+l))⁻¹) =
      rightLiftFrame gLift z (gammaSU l) := by
    funext x
    rw [native_right_lift]
    unfold rightLiftFrame gLift z
    group
  have hhinv : (fun x => (g x * (gammaSU (k x+l))⁻¹)⁻¹) =
      (fun x => (rightLiftFrame gLift z (gammaSU l) x)⁻¹) := by
    funext x
    exact congrArg (fun a : G => a⁻¹) (congrFun hh x)
  rw [hh,hhinv]
  exact repaired_deck_cov U gLift z (gammaSU l)
    (fun x => center_zpow_cases _) paths F

end
end XuGap.ActualRepairNativeDeckChoiceDec30
#print axioms XuGap.ActualRepairNativeDeckChoiceDec30.native_right_lift
#print axioms XuGap.ActualRepairNativeDeckChoiceDec30.native_repaired_lift
