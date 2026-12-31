import ConnectedGas.JointBill

/-! Measurability of the signed coefficient before any integration. The repeated-key decision uses only the fixed occurrence record. -/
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
variable [MeasurableSpace Ω] (om : pathMeasurable A) (pc : pathMeasurable C)
    (c : Ω → I → ℂ) (mc : ∀ i, Measurable (fun x => c x i))

include ha hh om pc in
theorem joint_measured (u : Fin n → PhysicalKeys.roster A C k key s q h) (y : Finset Y) :
    Measurable (fun x => joint A C k key u x y) := by
  unfold joint
  generalize concatenate A C k key u = l
  by_cases ok : admissible A C k l
  · obtain ⟨e,t,eq⟩ := list_keys A C k l ok
    simp only [reduced,if_pos ok,eq,state_read A C k _ hh]
    exact measurable_read A C k e ha om pc h t y
  · simp only [reduced,if_neg ok,map_zero]
    exact measurable_const

include ha hh om pc mc in
theorem ordered_measured (u : Fin n → PhysicalKeys.roster A C k key s q h) (y : Finset Y) :
    Measurable (fun x => ordered A C k key c u x y) :=
  ((Finset.measurable_prod _ (fun i _ => mc (u i).1)).mul
    (joint_measured A C k key ha hh om pc u y)).div_const _

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.joint_measured
#print axioms XuGap.ConnectedGas.ordered_measured
