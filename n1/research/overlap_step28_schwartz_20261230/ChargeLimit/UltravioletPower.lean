import ChargeLimit.UltravioletLiteral

/-! Any claimed bound by a power strictly smaller than six must fail
even after removing an arbitrary fixed number of lattice spacings. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ultraviolet
open Ordered Cubes
variable {N : ℕ+} {k : ℕ} {a r : ℝ}
open Physical Tubes
variable {L : Regulators} {g : Test}

theorem power (hl : L.Scaling) (hs : Free.LatticeShort L) {α : ℝ} (hα : α < 6)
    {ε : ℝ} (hε : 0 < ε) (M C : ℝ) :
    ∀ᶠ n in atTop, ∃ x : Fin 2 → Lattice (L.N n),
      let y := sample (L.a n) x
      y 1 3 < 0 ∧ 0 < y 0 3 ∧ M * L.a n < distance y ∧ distance y < ε ∧
        C < (distance y)^α * ‖point L n x‖ := by
  obtain ⟨δ,hδ,he⟩ := necessary hl hs
  have ht := (log_with_power (sub_pos.mpr hα)).mul_const C
  rw [zero_mul] at ht
  obtain ⟨η,hη,hη'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ht.eventually (gt_mem_nhds hδ))
  filter_upwards [he (min ε η) (lt_min hε hη) (max M 0)] with n hn
  obtain ⟨x,hy⟩ := hn
  let y := sample (L.a n) x
  let d := distance y
  obtain ⟨h1,h0,hl',hu,hx⟩ := hy
  have hd : 0 < d := lt_of_le_of_lt
    (mul_nonneg (le_max_right _ _) (hl.positive n).le) hl'
  refine ⟨x,h1,h0,lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (hl.positive n).le) hl',
    hu.trans_le (min_le_left _ _),?_⟩
  have hv : (Real.log d)^2 * d^(6-α) * C < δ :=
    hη' ⟨hd,hu.trans_le (min_le_right _ _)⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ Real.log d ^ 2 * d^(6-α) by positivity)
  refine (hv.trans hx).trans_eq ?_
  change (Real.log d)^2 * d^6 * _ = _
  rw [← mul_assoc, mul_assoc (Real.log d ^ 2) (d^(6-α)),
    ← Real.rpow_add hd,sub_add_cancel]
  norm_num

end ChargeLimit.Ultraviolet
