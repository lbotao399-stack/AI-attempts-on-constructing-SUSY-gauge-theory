import ConnectedGas.Joint
import ConnectedGas.Weights

/-! The input coefficient at order n is the actual ordered product divided by n factorial. Sum over all exterior outputs after signed evaluation of the entire word. -/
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


variable (c : Ω → I → ℂ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (u : Fin n → PhysicalKeys.roster A C k key s q h) (z : Finset Y → Ω)
    (hc : ∀ y i, ‖c (z y) i‖ ≤ w i)

def ordered (u : Fin n → PhysicalKeys.roster A C k key s q h) (z : Ω) (y : Finset Y) :=
  (∏ i, c z (u i).1) * joint A C k key u z y / (n.factorial:ℂ)

def allOutputs :=
   ∑ y, hold A C k key u * ‖ordered A C k key c u (z y) y‖

theorem allOutputs_nn : 0 ≤ allOutputs A C k key c u z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hold_pos A C k key u).le (norm_nonneg _)

include g ha hh hs o sq hw hc in
theorem ordered_price :
    allOutputs A C k key c u z ≤ price (net A C k key D w) u := by
  have v := joint_price A C k key D g ha hh hs o sq w hw u z
  refine le_trans ?_ (div_le_div_of_nonneg_right v (by positivity : (0:ℝ) ≤ n.factorial))
  rw [Finset.mul_sum,Finset.sum_div,allOutputs]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [ordered,norm_div,norm_mul,norm_prod,Complex.norm_natCast,← mul_div_assoc,
    mul_left_comm (hold _ _ _ _ _)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => hc y _))
    (mul_nonneg (hold_pos _ _ _ _ _).le (norm_nonneg _))) (Nat.cast_nonneg _)

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.ordered
#print axioms XuGap.ConnectedGas.allOutputs
#print axioms XuGap.ConnectedGas.allOutputs_nn
#print axioms XuGap.ConnectedGas.ordered_price
