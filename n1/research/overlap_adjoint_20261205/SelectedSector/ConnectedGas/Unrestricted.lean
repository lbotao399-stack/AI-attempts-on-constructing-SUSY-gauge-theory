import ConnectedGas.JointBill

/-! Tonelli bound for the full exponential at one field. No volume-uniform claim for this unrestricted sum is needed. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths PhysicalKeys GroupedPaths ActualExteriorCoefficientRead851
variable {Ω Y I : Type} {N n : ℕ} {α s q h : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    {d : I → ℕ} (key : ∀ i, Fin (d i) ↪ Fin N)
open ActualWickTablePolynomial851
variable [Fintype Y] [LinearOrder Y] {R B η : ℝ}
    (ha : 0 ≤ α) (pr : 0 < R) (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1)
    (op : A.cap (s/R^3)) (p : C.cap (B*R^2)) (sq : squareRows C.price q)
variable (c : Ω → I → ℂ) (x : Ω) (y : Finset Y)
    (pay : ∀ v : Finset I, ∑ i ∈ v, ‖c x i‖ * (widthCost s q 1 B/R^3)^(d i) ≤ η)

include ha pr cap hs hb cut op p sq pay in
theorem unrestricted :
    let f := fun t : series (PhysicalKeys.roster A C k key (s/R^3) q h) =>
      ordered A C k key c t.2 x y
    Summable f ∧ (∑' t, ‖f t‖) ≤ Real.exp η := by
  intro f
  have a := PhysicalKeys.aggregate A C k key ha pr cap hs hb cut op p
    (fun i => ‖c x i‖) (fun _ => norm_nonneg _) pay
  have hh := (pow_pos pr 3).trans_le cap
  have ns := div_nonneg hs (pow_nonneg pr.le 3)
  have v := volume (gross A C k key (s := s/R^3) (q := q) (h := h) (fun i => ‖c x i‖))
    (fun t => mul_nonneg (norm_nonneg _) (ticket_nonneg _ _ _ _ ns hh.le t.2)) a
  have bd (t : series (PhysicalKeys.roster A C k key (s/R^3) q h)) :=
    ordered_bill A C k key ha hh ns op sq c x y t.2
  have sm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bd v.1
  exact ⟨sm.of_norm,(sm.tsum_le_tsum bd v.1).trans v.2⟩

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.unrestricted
