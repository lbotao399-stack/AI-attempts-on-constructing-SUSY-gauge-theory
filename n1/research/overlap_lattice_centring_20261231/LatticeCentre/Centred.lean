import LatticeCentre.Move
import LatticeCentre.Piece

/-! The scalar of the *given* notes is already centred to bounded error.
It is neither replaced by its mean nor required to have a Fourier ansatz. -/

noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set GoT LatticeGap LatticeDag LatticeDag.BoundsSplit

namespace LatticeCentre

variable {tr : Trajectory} {D : Notes tr}

theorem small_shift {r : ℕ} {f : Test} {b : ℝ} (h : small r f b) (w : E4) :
    small r (shiftT w f) b := fun j hj => (shiftT_norm w f j).trans (h _ hj)

/-- A bound uniform in the original ball centre. Only the threshold for
the period and the cutoff depends on the safety distance to the seam. -/
theorem quantitative (g : Grid D) (c : Conventions D) (t : GridTranslation D)
    (p : ReflectionPositive D) (u : FilledCells D) (v : ∀ i N, vac (massless tr) i N ≠ 0)
    {V : Label} (hV : V ∈ D.G) :
    ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ρ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      ∀ (x : E4) (f : Test), tsupport f ⊆ Metric.closedBall x ρ →
        Inside tr i δ [(V, f)] → small r f 1 →
          ‖wordVal D.R D.z i N [(V, f)]‖ ≤ C * (1 + |2 * ρ + 2 * D.a₀|) ^ 8 := by
  obtain ⟨C, r, hc, localB⟩ := on_ball g c t p u v hV (2 * 2 + 2 * D.a₀)
  obtain ⟨W, hw, extend⟩ := extend_bound r
  refine ⟨r, W * C, mul_nonneg hw hc, fun ρ δ d => ?_⟩
  let R := 2 * ρ + 2 * D.a₀
  filter_upwards [localB, recenter g c t v hV ρ δ d, recenter g c t v hV 2 1 one_pos,
    tr.side_lim.eventually_ge_atTop (2 * (R + 1))] with i a b e big
  filter_upwards [a, b, e] with N localN outer inner x f supp hin unit
  obtain ⟨w, sw, eq⟩ := outer x f supp hin
  rw [← reading_eq c V (v i N), ← eq, mul_right_comm W C]
  refine extend hc ?_ _ sw (small_shift unit w)
  intro y h yh z smallh
  have ins : Inside tr i 1 [(V, h)] := central_inside big z V
  obtain ⟨q, sq, eq'⟩ := inner y h yh ins
  rw [← eq']
  exact localN _ sq (small_shift smallh q)

/-- The exact upstream proposition, on the same scalar and for all its
original labels, radii and cutoffs. -/
theorem centred (g : Grid D) (c : Conventions D) (t : GridTranslation D)
    (p : ReflectionPositive D) (u : FilledCells D) (v : ∀ i N, vac (massless tr) i N ≠ 0) :
    ScalarCentred D := by
  intro V hV
  obtain ⟨r, C, _, h⟩ := quantitative g c t p u v hV
  exact ⟨r, fun ρ δ d => ⟨C * (1 + |2 * ρ + 2 * D.a₀|) ^ 8, h ρ δ d⟩⟩

end LatticeCentre

#print axioms LatticeCentre.small_shift
#print axioms LatticeCentre.quantitative
#print axioms LatticeCentre.centred
