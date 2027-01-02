import ConnectedGas.Restore
import ConnectedGas.Exponential
import ConnectedGas.Volume

/-! The unrestricted exponent is absolutely summable using the positive single-vertex prices. The signed evaluation need not factor. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths PhysicalKeys GroupedPaths ActualExteriorCoefficientRead851
variable {Ω Y I : Type} {N n : ℕ} {α s q h : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    {d : I → ℕ} (key : ∀ i, Fin (d i) ↪ Fin N)
open ActualWickTablePolynomial851
variable [Fintype Y] [LinearOrder Y] {B : ℝ}
    (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s)
    (o : A.cap s) (p : C.cap B) (sq : squareRows C.price q)

include ha hh hs o sq in
theorem joint_bill (x : Ω) (y : Finset Y)
    (u : Fin n → PhysicalKeys.roster A C k key s q h) :
    ‖joint A C k key u x y‖ ≤ ∏ i, amount A C k key (u i) := by
  rw [joint,← total_bill]
  generalize concatenate A C k key u = l
  by_cases ok : admissible A C k l
  · obtain ⟨e,t,eq⟩ := list_keys A C k l ok
    rw [reduced,if_pos ok,eq,state_read _ _ _ _ hh,billed]
    exact read_le A C k e ha hh zero_le_one hs o sq t x y
  · rw [reduced,if_neg ok,map_zero,norm_zero]
    exact bill_nn A C k hs hh.le q l

def gross (w : I → ℝ) (t : PhysicalKeys.roster A C k key s q h) :=
  w t.1 * amount A C k key t

include ha hh hs o sq in
theorem ordered_bill (c : Ω → I → ℂ) (x : Ω) (y : Finset Y)
    (u : Fin n → PhysicalKeys.roster A C k key s q h) :
    ‖ordered A C k key c u x y‖ ≤ price (gross A C k key (fun i => ‖c x i‖)) u := by
  rw [ordered,norm_div,norm_mul,norm_prod,Complex.norm_natCast]
  simp only [price,gross,Finset.prod_mul_distrib]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (joint_bill A C k key
    ha hh hs o sq x y u) (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (Nat.cast_nonneg _)

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.joint_bill
#print axioms XuGap.ConnectedGas.gross
#print axioms XuGap.ConnectedGas.ordered_bill
