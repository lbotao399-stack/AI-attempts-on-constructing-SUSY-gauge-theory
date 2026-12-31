import ConnectedGas.Unrestricted

/-! Take the full output sum before the exponential estimate. There is no factor for the cardinality of the exterior basis. -/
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

include ha cap pr hs op sq in
theorem joint_outputs (u : Fin n → PhysicalKeys.roster A C k key (s/R^3) q h) :
    ∑ y, ‖joint A C k key u x y‖ ≤ ∏ i, amount A C k key (u i) := by
  have hh := (pow_pos pr 3).trans_le cap
  have ns := div_nonneg hs (pow_nonneg pr.le 3)
  rw [← total_bill]
  unfold joint
  generalize concatenate A C k key u = l
  by_cases ok : admissible A C k l
  · obtain ⟨e,t,eq⟩ := list_keys A C k l ok
    simp only [reduced,if_pos ok,eq,state_read A C k _ hh,billed]
    refine le_trans ?_ (output_bound A C k e ha hh zero_le_one ns op sq t (fun _ => x))
    exact Finset.sum_le_sum fun _ _ =>
      le_mul_of_one_le_left (norm_nonneg _) (fees_ge A C k e ha zero_le_one t)
  · simp only [reduced,if_neg ok,map_zero,norm_zero,Finset.sum_const_zero]
    exact bill_nn A C k ns hh.le q l

include ha cap pr hs op sq in
theorem ordered_outputs (u : Fin n → PhysicalKeys.roster A C k key (s/R^3) q h) :
    ∑ y, ‖ordered A C k key c u x y‖ ≤ price (gross A C k key (fun i => ‖c x i‖)) u := by
  simp only [ordered,norm_div,norm_mul,norm_prod,Complex.norm_natCast,← Finset.sum_div,
    ← Finset.mul_sum,price,gross,Finset.prod_mul_distrib]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (joint_outputs A C k key
    ha pr cap hs op sq x u) (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (Nat.cast_nonneg _)

include ha pr cap hs hb cut op p sq pay in
theorem finite_volume (v : Finset (series (PhysicalKeys.roster A C k key (s/R^3) q h))) :
    (∑ t ∈ v, ∑ y, ‖ordered A C k key c t.2 x y‖) ≤ Real.exp η := by
  have a := PhysicalKeys.aggregate A C k key ha pr cap hs hb cut op p
    (fun i => ‖c x i‖) (fun _ => norm_nonneg _) pay
  have hh := (pow_pos pr 3).trans_le cap
  have ns := div_nonneg hs (pow_nonneg pr.le 3)
  have nn (t : PhysicalKeys.roster A C k key (s/R^3) q h) :
      0 ≤ gross A C k key (fun i => ‖c x i‖) t :=
    mul_nonneg (norm_nonneg _) (ticket_nonneg _ _ _ _ ns hh.le t.2)
  have e := volume _ nn a
  exact (Finset.sum_le_sum (fun t _ => ordered_outputs A C k key ha pr cap hs op sq c x t.2)).trans
    ((e.1.sum_le_tsum v (fun _ _ => price_nn _ nn _)).trans e.2)

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.joint_outputs
#print axioms XuGap.ConnectedGas.ordered_outputs
#print axioms XuGap.ConnectedGas.finite_volume
