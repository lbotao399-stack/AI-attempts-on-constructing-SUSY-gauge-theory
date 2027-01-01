import ThermalWords.Endcaps
import ThermalWords.EveryPolynomial

/-! Mass can be taken through a complete scaled source product before any Pfaffian is evaluated. -/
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
variable {m : ℝ} {r : ℂ}

theorem move_mixed (h : Filled F occupation) (hr : r ≠ 0) (hm : r^2 = 1 - (m:ℂ)) (i : Slot n) :
    mixed F r i * flow (insertion F) m =
      r⁻¹ • (flow (insertion F) m * col F true i) := by
  have hc : Commute (col F false i) (flow (insertion F) m) :=
    ((mass_commute F h i).smul_right m).exp_right ℝ
  rw [mixed,add_mul,smul_mul_assoc,smul_mul_assoc,hc.eq,move_Y F h,
    ← Complex.coe_smul,← mul_smul_comm,← mul_smul_comm,← mul_add,← mul_smul_comm]
  have e : r + r⁻¹ * (m:ℂ) - r⁻¹ = 0 := by
    field_simp
    linear_combination hm
  congr 1
  rw [surplus,smul_add,smul_sub,smul_smul]
  nth_rw 1 [show r = r⁻¹ - r⁻¹ * (m:ℂ) from by linear_combination e]
  module

theorem move_product (h : Filled F occupation) (hr : r ≠ 0) (hm : r^2 = 1 - (m:ℂ))
    (l : List (Slot n)) :
    (l.map (mixed F r)).prod * flow (insertion F) m =
      (r⁻¹)^l.length • (flow (insertion F) m * (l.map (col F true)).prod) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,mul_assoc,ih,
      mul_smul_comm,← mul_assoc,move_mixed F h hr hm,smul_mul_assoc,mul_assoc,
      smul_smul,List.length_cons,pow_succ]

theorem move_top (h : Filled F occupation) (hr : r ≠ 0) (hm : r^2 = 1 - (m:ℂ)) :
    top (mixed F r) * flow (insertion F) m =
      (r⁻¹)^slotCount n • (flow (insertion F) m * top (col F true)) := by
  simpa only [List.map_ofFn,List.length_ofFn,top,productRows,Function.comp_def] using
    move_product F h hr hm (List.ofFn (slotOrder n).symm)

#print axioms ThermalWords.move_mixed
#print axioms ThermalWords.move_product
#print axioms ThermalWords.move_top

end ThermalWords
end
