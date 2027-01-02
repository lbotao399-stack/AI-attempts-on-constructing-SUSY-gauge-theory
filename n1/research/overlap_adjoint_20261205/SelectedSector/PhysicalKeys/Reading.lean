import PhysicalKeys.Roster

/-! Recovery and absolute price for a countable input family on one chart. A coefficient may depend on the same field as every transfer entry. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths OccupiedCover
variable {Ω Y I : Type} {N : ℕ} {α s q B R h η : ℝ} {d : I → ℕ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : ∀ i, Fin (d i) ↪ Fin N)

variable [Fintype Y] [LinearOrder Y] (c : Ω → I → ℂ)

def payload (t : roster A C k key s q h) (y : Finset Y) (x : Ω) :=
  c x t.1 * reading A C k (key t.1) h (selection A C k key t) x y

theorem measured [MeasurableSpace Ω] (ha : 0 ≤ α) (o : pathMeasurable A) (p : pathMeasurable C)
    (mc : ∀ i, Measurable (fun x => c x i)) (t : roster A C k key s q h) (y : Finset Y) :
    Measurable (payload A C k key c t y) :=
  (mc _).mul (measurable_read A C k _ ha o p h _ y)

theorem charged (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s)
    (o : A.cap s) (sq : squareRows C.price q)
    (t : roster A C k key s q h) (x : Ω) :
    (∑ y, fees A C k (key t.1) 1 (selection A C k key t) * ‖payload A C k key c t y x‖) ≤
      ‖c x t.1‖ * amount A C k key t := by
  simp only [payload,norm_mul,mul_left_comm (fees _ _ _ _ _ _) ‖c x t.1‖]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (output_bound A C k _ ha hh zero_le_one hs o sq
    (selection A C k key t) (fun _ => x)) (norm_nonneg _)

variable (ha : 0 ≤ α) (pr : 0 < R) (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1)
    (op : A.cap (s/R^3)) (p : C.cap (B*R^2)) (sq : squareRows C.price q)

variable (pay : ∀ x (v : Finset I), ∑ i ∈ v, ‖c x i‖ * (widthCost s q 1 B/R^3)^(d i) ≤ η)

include ha pr cap hs hb cut op p sq pay in
theorem plain (x : Ω) (v : Finset (roster A C k key (s/R^3) q h)) :
    (∑ t ∈ v, ∑ y, ‖payload A C k key c t y x‖) ≤ η := by
  have hh := (pow_pos pr 3).trans_le cap
  have ns := div_nonneg hs (pow_nonneg pr.le 3)
  obtain ⟨sm,z⟩ := aggregate A C k key ha pr cap hs hb cut op p
    (fun i => ‖c x i‖) (fun _ => norm_nonneg _) (pay x)
  refine le_trans ?_ ((sm.sum_le_tsum v fun t _ => mul_nonneg (norm_nonneg _)
    (ticket_nonneg _ _ _ _ ns hh.le t.2)).trans z)
  refine Finset.sum_le_sum fun t _ => le_trans ?_ (charged A C k key c ha hh ns op sq t x)
  exact Finset.sum_le_sum fun _ _ => le_mul_of_one_le_left
    (norm_nonneg _) (fees_ge A C k _ ha zero_le_one _)

include ha pr cap hs hb cut op p sq pay in
theorem total (x : Ω) (y : Finset Y) :
    HasSum (fun t : roster A C k key (s/R^3) q h => payload A C k key c t y x)
      (∑' i, c x i * wordRead (A.read x) (C.read x) (key i) h y) := by
  let f := fun t : roster A C k key (s/R^3) q h => payload A C k key c t y x
  have bound (v : Finset (roster A C k key (s/R^3) q h)) : ∑ t ∈ v, ‖f t‖ ≤ η :=
    (Finset.sum_le_sum (fun t _ => Finset.single_le_sum
      (f := fun z => ‖payload A C k key c t z x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ y))).trans (plain A C k key c ha pr cap hs hb cut op p sq pay x v)
  have sm : Summable f := (summable_of_sum_le (fun _ => norm_nonneg _) bound).of_norm
  have eq (i : I) : HasSum (fun τ => f ⟨i,τ⟩)
      (c x i * wordRead (A.read x) (C.read x) (key i) h y) :=
    (independent_sum A C k (key i) ha ((pow_pos pr 3).trans_le cap) zero_le_one
      (div_nonneg hs (pow_nonneg pr.le 3)) op p sq x y).mul_left (c x i)
  rw [(sm.hasSum.sigma eq).tsum_eq]
  exact sm.hasSum

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.payload
#print axioms XuGap.PhysicalKeys.measured
#print axioms XuGap.PhysicalKeys.charged
#print axioms XuGap.PhysicalKeys.plain
#print axioms XuGap.PhysicalKeys.total
