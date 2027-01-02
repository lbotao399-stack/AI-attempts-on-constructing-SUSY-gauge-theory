import ConnectedGas.Concatenate

/-! Evaluate all letters in one ordered Wick table, including sends across input vertices. The factorized quantity is the absolute majorant. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths PhysicalKeys GroupedPaths ActualExteriorCoefficientRead851
variable {Ω Y I : Type} {N n : ℕ} {α s q h : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    {d : I → ℕ} (key : ∀ i, Fin (d i) ↪ Fin N)

open OccupiedCover ActualNativeFaceSelectorBall851
variable {m a : ℕ} [NeZero m] {U : Ω → ActualFiniteSU2OverlapU01.Config m}
    {X : Fin N → ActualFiniteSU2OverlapU01.Site m}
    {Z : Y → ActualFiniteSU2OverlapU01.Site m}
    (D : letter A C k → chains m)

variable [Fintype Y] [LinearOrder Y] (g : assigned A C k U X Z a D)
    (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s) (o : A.cap s) (sq : squareRows C.price q)

def joint (u : Fin n → PhysicalKeys.roster A C k key s q h) (z : Ω) (y : Finset Y) :=
  actualOutputCoefficient y (reduced A C k h z (concatenate A C k key u))

def hold (u : Fin n → PhysicalKeys.roster A C k key s q h) :=
  ∏ i, residual A C k key (u i)

omit [Fintype Y] [LinearOrder Y] in
theorem hold_pos (u : Fin n → PhysicalKeys.roster A C k key s q h) :
    0 < hold A C k key u := Finset.prod_pos fun _ _ => Real.exp_pos _

include g ha hh hs o sq in
theorem joint_price (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (u : Fin n → PhysicalKeys.roster A C k key s q h) (z : Finset Y → Ω) :
    (∏ i, w (u i).1) * (∑ y, hold A C k key u * ‖joint A C k key u (z y) y‖) ≤
      ∏ i, net A C k key D w (u i) := by
  have b := list_bound A C k D g ha hh hs o sq (concatenate A C k key u) z
  rw [total_chains,total_bill] at b
  simp only [net,Finset.prod_div_distrib,Finset.prod_mul_distrib]
  have pos : 0 < ∏ i, fullSize A C k key D (u i) := Finset.prod_pos fun _ _ => Real.exp_pos _
  refine (le_div_iff₀ pos).mpr ?_
  rw [mul_assoc,mul_comm _ (∏ i, fullSize A C k key D (u i))]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => hw _)
  rw [Finset.mul_sum]
  simp only [← mul_assoc]
  exact b

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.joint
#print axioms XuGap.ConnectedGas.hold
#print axioms XuGap.ConnectedGas.hold_pos
#print axioms XuGap.ConnectedGas.joint_price
