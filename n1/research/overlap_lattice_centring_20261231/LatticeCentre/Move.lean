import LatticeCentre.Geometry
import LatticeCentre.Local

/-! Uniformity in the centre using the original grid translations only.
The finite set of allowed shifts may grow with the period. -/

noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set GoT LatticeGap LatticeDag LatticeDag.BoundsSplit

namespace LatticeCentre

variable {tr : Trajectory} {D : Notes tr}

theorem central_inside {R δ : ℝ} {i : ℕ} (h : 2 * (R + δ) ≤ tr.side i)
    {f : Test} (s : tsupport f ⊆ Metric.closedBall 0 R) (V : Label) : Inside tr i δ [(V,f)] := by
  intro p hp x hx μ
  obtain rfl := List.mem_singleton.mp hp
  have w : |x μ| ≤ ‖x‖ := PiLp.norm_apply_le x μ
  have m : ‖x‖ ≤ R := by simpa using s hx
  linarith

theorem recenter (g : Grid D) (c : Conventions D) (t : GridTranslation D)
    (v : ∀ i N, vac (massless tr) i N ≠ 0)
    {V : Label} (hV : V ∈ D.G) (ρ δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ (x : E4) (f : Test), tsupport f ⊆ Metric.closedBall x ρ →
      Inside tr i δ [(V,f)] → ∃ w : E4, tsupport (shiftT w f) ⊆ Metric.closedBall 0 (2 * ρ + 2 * D.a₀) ∧
        reading D c V i N (shiftT w f) = reading D c V i N f := by
  classical
  filter_upwards [t, tr.side_lim.eventually_ge_atTop (2 * (2 * ρ + 2 * D.a₀ + δ))] with i ti hi
  obtain ⟨S, hs⟩ := pick g.pos (tr.side i / 2 - δ)
  have allowed : ∀ W ∈ ({V} : Finset Label), W ∈ D.G := by simpa using hV
  filter_upwards [(Filter.eventually_all_finset S).mpr fun q _ => ti {V} δ q allowed hδ] with N tn x f s inn
  by_cases hf : (tsupport f).Nonempty
  · obtain ⟨y, hy⟩ := hf
    obtain ⟨q, hq, near⟩ := hs y (inn (V, f) List.mem_cons_self y hy)
    have inside := stays s hy near
    refine ⟨offset D.a₀ q, inside, ?_⟩
    rw [reading_eq c V (v i N), reading_eq c V (v i N)]
    have hin : Inside tr i δ [(V,shiftT (offset D.a₀ q) f)] :=
      central_inside (tr := tr) (i := i) (δ := δ) hi inside V
    have eq := tn q hq [(V,f)] (by simp) inn
    exact eq hin
  · refine ⟨0, fun y hy => (hf ⟨_, shiftT_supp hy⟩).elim, ?_⟩
    congr 1
    apply SchwartzMap.ext
    intro y
    change f (y - 0) = f y
    rw [sub_zero]

end LatticeCentre

#print axioms LatticeCentre.central_inside
#print axioms LatticeCentre.recenter
