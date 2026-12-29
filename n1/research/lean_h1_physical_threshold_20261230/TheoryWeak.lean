import TheoryNarrow

/-!
# Normalized minimizing sequences go weakly to zero

There are two separate limits. First choose a fixed cutoff for the test
vector, then use concentration of the varying sequence at that cutoff.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Physical
open GoT.Ward

variable {T : Theory}

theorem weak_zero (h : SYM T) (M : Model T) {v : ℕ → T.U.smooth}
    (hv : Minimizes (T := T) (edge M) v) (x : T.H) :
    Tendsto (fun n => ⟪x, (v n : T.H)⟫_ℂ) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨d, hd, near⟩ := near_cut M.toBase x (edge M) (half_pos pos)
  rw [edge, (probe h M).2.1] at near
  have t := (tail_zero h M hv hd).const_mul ‖x‖
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds (half_pos pos))] with n hn
  have eq : ⟪x, (v n : T.H)⟫_ℂ =
      ⟪x, (v n : T.H) - M.J.cut d (v n)⟫_ℂ +
      ⟪M.J.cut d x - M.J.cut 0 x, (v n : T.H)⟫_ℂ := by
    rw [inner_sub_right, inner_sub_left, vacuum_perp h M.toBase (hv.1 n),
      (M.J.cut_band d).hermitian, sub_zero, sub_add_cancel]
  rw [dist_zero_right, eq]
  apply (norm_add_le _ _).trans_lt
  apply (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans_lt
  rw [hv.2.1 n, mul_one]
  exact (add_lt_add hn near).trans_eq (add_halves ε)

#print axioms GoT.Physical.weak_zero
end GoT.Physical
