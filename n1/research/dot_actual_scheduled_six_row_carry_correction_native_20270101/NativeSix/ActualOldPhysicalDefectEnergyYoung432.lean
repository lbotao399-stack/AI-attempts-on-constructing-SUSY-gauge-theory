import ActualOldPhysicalDefectEnergyLocalLower432
import Mathlib.Tactic.FieldSimp

/-! Local Young price for the two exact original physical defects.
The row and mismatch receipts still come from the actual curved cut model. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
open Matrix
variable {F C D : Type*} [Fintype F] [Fintype C] [Fintype D] [DecidableEq C]

theorem actualOldPhysicalYoungPrice432 (x y η:ℝ)(hη:0<η):
    2* |x| *y ≤ η*x^2+y^2/η := by
  have h : 2* |x| *y - η*x^2 ≤ y^2/η := by
    apply (le_div_iff₀ hη).mpr
    nlinarith [sq_nonneg (η* |x|-y), sq_abs x,
      congrArg (fun z:ℝ => η^2*z) (sq_abs x)]
  linarith

theorem actualOldPhysicalDefectEnergyYoung432
    (M:Matrix F C ℝ)(N:Matrix D C ℝ)(e:F→ℝ)(E:C→ℝ)
    (g r η:C→ℝ)
    (hg:∀i:C, (∑ j:C, |((Mᵀ*M+Nᵀ*N-1 : Matrix C C ℝ)) i j|)≤g i)
    (hr:∀i:C, |(Mᵀ*ᵥe-E) i|≤r i)
    (hη:∀i:C,0<η i):
    (e-M*ᵥE)⬝ᵥ(e-M*ᵥE)+(N*ᵥE)⬝ᵥ(N*ᵥE)
      - (∑ i:C, E i^2*g i) - (∑ i:C, (η i*E i^2+r i^2/η i))
       ≤ e⬝ᵥe-E⬝ᵥE := by
  have hb:=actualOldPhysicalDefectEnergyPricedLower432 M N e E g r hg hr
  have h : 2*(∑ i:C, |E i| *r i) ≤ ∑ i:C, (η i*E i^2+r i^2/η i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simpa [mul_assoc] using actualOldPhysicalYoungPrice432 (E i) (r i) (η i) (hη i)
  linarith

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldPhysicalDefectEnergyYoung432
