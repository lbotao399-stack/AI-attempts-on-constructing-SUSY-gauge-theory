import ChargeLimit.Bulk.Pivots

/-! The dependencies of each selected plaquette are either tree links, root links, or strictly later pivots. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open Force (chord faces)
variable {N : ℕ+} {x y : Lattice N} {i j k : Fin 4} {β r s : ℝ} {c : SU2 → ℝ}

lemma later (hx : x ≠ corner N) (hj : j ≠ dir x)
    (he : (x+unitStep (dir x),j) ∈ pivots N) :
    rank (x,j) < rank (x+unitStep (dir x),j) := by
  obtain ⟨hy,hk⟩ := pivot.mp he
  have hr := phase_mono (forward hx hy) hj hk
  exact Prod.Lex.lt_iff.mpr (hr.lt_or_eq.imp_right fun hw => ⟨hw,height_up hx⟩)

lemma wrap (hx : x ≠ corner N) (hj : j ≠ dir x)
    (he : (x+unitStep j,dir x) ∈ pivots N) :
    rank (x,j) < rank (x+unitStep j,dir x) := by
  have hy : x+unitStep j ≠ corner N := (pivot.mp he).1
  have hk : dir (x+unitStep j) ≠ dir x := (pivot.mp he).2.symm
  obtain ⟨hd,hl⟩ := (transverse hx hy hj).resolve_left hk
  refine Prod.Lex.left _ _ (show phase (dir x) j < phase (dir (x+unitStep j)) (dir x) from ?_)
  rw [hd,phase,if_pos hl,phase,if_neg hl.not_gt]
  omega

lemma exclude {e : Edge N} (he : e ∈ pivots N) (hx : x ≠ corner N) (hj : j ≠ dir x)
    (ho : rank e ≤ rank (x,j)) :
    (x,dir x) ≠ e ∧ (x + unitStep (dir x),j) ≠ e ∧ (x + unitStep j,dir x) ≠ e := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact (pivot.mp he).2 rfl
  · rintro rfl
    exact (later hx hj he).not_ge ho
  rintro rfl
  exact (wrap hx hj he).not_ge ho

end ChargeLimit.Bulk
