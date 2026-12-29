import XuGap.Sprint01FittedReading

/-!
# The derivative of the registered AP Ward quotient

Use the same six real scalar readings as the original ratio. Their
three zero conditions and the nonzero denominator factors are explicit.
The complex chiral contributions are summed before the final division.
-/
noncomputable section
namespace XuGap.Sprint01
open Finset ActualU03WardMass948

variable {r : XuGap.ActualU1FiniteRegulator} {I J V K : Type}
    [Fintype I] [Fintype J] [Fintype K] [AddCommGroup V] [Module ℂ V]

theorem physicalRatio (p : K → Fitted r I J V)
    {c₁ c₂ s₁ s₂ τ₁ τ₂ : ℝ → ℝ} {dc₁ dc₂ ds₁ ds₂ dt₁ dt₂ : ℝ}
    (hc₁ : HasDerivAt c₁ dc₁ 0) (hc₂ : HasDerivAt c₂ dc₂ 0)
    (hs₁ : HasDerivAt s₁ ds₁ 0) (hs₂ : HasDerivAt s₂ ds₂ 0)
    (ht₁ : HasDerivAt τ₁ dt₁ 0) (ht₂ : HasDerivAt τ₂ dt₂ 0)
    (h₁ : c₁ 0 = 0) (h₂ : s₂ 0 = 0) (h₃ : τ₂ 0 = 0)
    (hc : c₂ 0 ≠ 0) (ht : τ₁ 0 ≠ 0) (hu : ∀ j, (p j).branch.u₁ ≠ 0)
    (χ : ∑ j, (p j).branch.c = (c₂ 0:ℂ))
    (S : ∑ j, (p j).branch.ds = (ds₂:ℂ))
    (T : ∑ j, (p j).branch.dt = (dt₂:ℂ)) :
    let read := fun m => wardMass (c₁ m) (c₂ m) (s₁ m) (s₂ m) (τ₁ m) (τ₂ m)
    let A := -s₁ 0 / τ₁ 0
    c₁ 0*τ₂ 0-c₂ 0*τ₁ 0 ≠ 0 ∧
    HasDerivAt read (ratioSlope (c₂ 0) (τ₁ 0) (s₁ 0) ds₂ dt₂) 0 ∧
    ((deriv read 0 - 2 : ℝ):ℂ) = -(∑ j, (p j).remainder (A:ℂ))/(c₂ 0:ℂ) := by
  have hd := ratioDerivative hc₁ hc₂ hs₁ hs₂ ht₁ ht₂ h₁ h₂ h₃ hc ht
  refine ⟨(mass_zero _ _ (s₁ 0) _ _ _ 1 h₁ h₂ h₃ hc ht zero_lt_one).1, hd, ?_⟩
  dsimp only
  rw [hd.deriv]
  exact combinedSlope (fun j => (p j).branch)
    (fun j => (p j).remainder ((-s₁ 0 / τ₁ 0:ℝ):ℂ))
    (c₂ 0) (τ₁ 0) (s₁ 0) ds₂ dt₂ hc ht χ S T
    (fun j => (p j).shiftedReading _ (hu j))

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.physicalRatio
#print axioms XuGap.Sprint01.Five
#print axioms XuGap.Sprint01.Fixed.Idx
#print axioms XuGap.ActualU03WardMass948.wardMass
