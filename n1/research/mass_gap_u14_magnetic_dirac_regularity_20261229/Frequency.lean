import XuGap.ActualNativeHaarWeights
import XuGap.NativePTransitions947
import Mathlib.Analysis.PSeries

/-!
# A summable frequency bound on all four integer axes
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory


open XuGap.NativePTransitions947 (Shift)
open XuGap.ActualNativeHaarWeights (displacementEquiv)

def height (k : Shift) : ℝ := 1 + ‖k‖

theorem height_pos (k : Shift) : 0 < height k := by unfold height; positivity

def major (n : ℤ) : ℝ := ((1+‖n‖)^2)⁻¹

theorem major_pos (n : ℤ) : 0 < major n := by unfold major; positivity

theorem major_sum : Summable major := by
  have a := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [major,one_div,add_comm] using a

theorem four_sum :
    Summable (fun k : Shift => ∏ i, major (k i)) := by
  have a := summable_mul_of_summable_norm major_sum.norm major_sum.norm
  have b := summable_mul_of_summable_norm major_sum.norm a.norm
  have g := summable_mul_of_summable_norm major_sum.norm b.norm
  refine (displacementEquiv.summable_iff.mpr g).congr ?_
  intro k
  simp [Fin.prod_univ_four,displacementEquiv,mul_assoc]

theorem height_sum : Summable (fun k : Shift => (height k ^ 8)⁻¹) := by
  refine Summable.of_nonneg_of_le (fun k => by have := height_pos k; positivity) ?_ four_sum
  intro k
  have d : ∀ i : Fin 4, (height k ^ 2)⁻¹ ≤ major (k i) := by
    intro i
    unfold major
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (add_le_add_left (norm_le_pi_norm k i) 1) _
  have q := Finset.prod_le_prod (s:=Finset.univ)
    (fun i _ => by have := height_pos k; positivity) (fun i _ => d i)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,inv_pow,←pow_mul] at q
  exact q

def Rapid (a : Shift → ℂ) :=
  ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Shift, ‖a k‖ * height k ^ r ≤ C

variable {a : Shift → ℂ}

theorem Rapid.moment (p : Rapid a) (r : ℕ) :
    Summable (fun k => ‖a k‖ * height k ^ r) := by
  obtain ⟨C,_,h⟩ := p (r+8)
  refine Summable.of_nonneg_of_le (fun k => by have := height_pos k; positivity) ?_
    (height_sum.mul_left C)
  intro k
  have t := height_pos k
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_assoc,←pow_add]
  exact h k

theorem Rapid.summable (p : Rapid a) : Summable a := by
  apply Summable.of_norm
  simpa only [pow_zero,mul_one] using p.moment 0

#print axioms XuGap.MagneticGrid.Regularity.height
#print axioms XuGap.MagneticGrid.Regularity.height_pos
#print axioms XuGap.MagneticGrid.Regularity.major
#print axioms XuGap.MagneticGrid.Regularity.major_pos
#print axioms XuGap.MagneticGrid.Regularity.major_sum
#print axioms XuGap.MagneticGrid.Regularity.four_sum
#print axioms XuGap.MagneticGrid.Regularity.height_sum
#print axioms XuGap.MagneticGrid.Regularity.Rapid
#print axioms XuGap.MagneticGrid.Regularity.Rapid.moment
#print axioms XuGap.MagneticGrid.Regularity.Rapid.summable

end XuGap.MagneticGrid.Regularity
