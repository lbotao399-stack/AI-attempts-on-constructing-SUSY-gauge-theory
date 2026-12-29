import TheoryOptimal

/-!
# The vacuum band and right limits in the same joint calculus
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Physical
open GoT.Ward

variable {T : Theory}

theorem vacuum_perp (h : SYM T) (b : Base T) {v : T.H}
    (hv : ⟪(T.Ω : T.H), v⟫_ℂ = 0) (x : T.H) :
    ⟪b.J.cut 0 x, v⟫_ℂ = 0 := by
  have vac := h.vacuum_unique (b.J.cut 0 x) (fun y => by
    rw [← b.trans y]
    exact b.J.fixed_of_ground ((b.J.cut_band 0).idem x) _)
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp vac
  rw [← hz, inner_smul_left, hv, mul_zero]

theorem cut_from_above (b : Base T) (x : T.H) {e : ℝ} {a : ℕ → ℝ}
    (above : ∀ n, e ≤ a n) (lim : Tendsto a atTop (𝓝 e)) :
    Tendsto (fun n => b.J.cut (a n) x) atTop (𝓝 (b.J.cut e x)) := by
  have pt (p : XuGap.FourMomentum) : Tendsto (fun n => XuGap.energySymbol (a n) p)
      atTop (𝓝 (XuGap.energySymbol e p)) := by
    refine tendsto_const_nhds.congr' ?_
    rcases le_or_gt p.1 e with hp | hp
    · exact Eventually.of_forall fun n => by simp [XuGap.energySymbol, hp, hp.trans (above n)]
    filter_upwards [lim.eventually (gt_mem_nhds hp)] with n hn
    simp [XuGap.energySymbol, not_le.mpr hp, not_le.mpr hn]
  have bd (n : ℕ) (p : XuGap.FourMomentum) :
      ‖XuGap.energySymbol (a n) p - XuGap.energySymbol e p‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (XuGap.energySymbol_unit _ _)
      (XuGap.energySymbol_unit _ _)).trans (by norm_num))
  exact b.J.strong _ _ (fun _ => XuGap.energySymbol_bounded _)
    (XuGap.energySymbol_bounded e) bd pt x

theorem nonflat_above (h : SYM T) (M : Model T) {d : ℝ} (hd : edge M < d) :
    M.J.cut d ≠ M.J.cut 0 := by
  intro flat
  have low := floor_of_flat h M.toBase ((edge_pos h M).trans hd).le flat
  exact not_le.mpr hd ((best_floor h M).2 low)

#print axioms GoT.Physical.vacuum_perp
#print axioms GoT.Physical.cut_from_above
#print axioms GoT.Physical.nonflat_above
end GoT.Physical
