import LatticeCentre.Uniform
import LatticeDag.Checks.MeanScalar

/-! Apply the compact test argument to a single ordinary insertion.
All chessboard hypotheses concern the massless notes, so the auxiliary
mass comparison here is equality, independently of the programme mass. -/

noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set GoT LatticeGap LatticeDag LatticeDag.BoundsSplit

namespace LatticeCentre

variable {tr : Trajectory} {D : Notes tr}

def reading (D : Notes tr) (c : Conventions D) (V : Label) (i N : ℕ) : Test →ₗ[ℂ] ℂ where
  toFun f := meanScalar D.R i N V f - D.z i N V f
  map_add' f g := by
    rw [(OneMap.meanScalar_linear D.R i N V).map_add, (c.linear i N V).map_add]
    abel
  map_smul' a f := by
    rw [(OneMap.meanScalar_linear D.R i N V).map_smul, (c.linear i N V).map_smul]
    exact (smul_sub _ _ _).symm

theorem reading_eq (c : Conventions D) (V : Label) {i N : ℕ}
    (hv : vac (massless tr) i N ≠ 0) (f : Test) :
    reading D c V i N f = wordVal D.R D.z i N [(V, f)] :=
  (wordVal_single D.R D.z hv V f).symm

theorem single {V : Label} {A : Finset Label} (hv : V ∈ A) {r : ℕ} {R : ℝ} {f : Test}
    (s : tsupport f ⊆ Metric.closedBall 0 R) (h : small r f 1) :
    UnitWord A 1 r 1 (Metric.closedBall 0 R) [(V, f)] where
  len := le_rfl
  label p hp := by obtain rfl := List.mem_singleton.mp hp; exact hv
  supp p hp := by obtain rfl := List.mem_singleton.mp hp; exact s
  norm p hp := by obtain rfl := List.mem_singleton.mp hp; exact h
  sep := by simp

theorem on_ball (g : Grid D) (c : Conventions D) (t : GridTranslation D)
    (p : ReflectionPositive D) (u : FilledCells D) (v : ∀ i N, vac (massless tr) i N ≠ 0)
    {V : Label} (hV : V ∈ D.G) (R : ℝ) :
    ∃ (C : ℝ) (r : ℕ), 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ f : Test,
      tsupport f ⊆ Metric.closedBall 0 R → small r f 1 → ‖reading D c V i N f‖ ≤ C := by
  let D' : Notes (massless tr) := ⟨D.R, D.z, D.G, D.θ, D.a₀⟩
  have hm : MassComparison D.R D.z D' := by
    intro _ _ _ _ _ _
    refine ⟨0, Eventually.of_forall fun i η hη => Eventually.of_forall fun N w _ => ?_⟩
    change ‖wordVal D.R D.z i N w - wordVal D.R D.z i N w‖ ≤ η
    simpa using hη.le
  obtain ⟨A, hA, gen, stable⟩ := c.orbit V hV
  obtain ⟨C, r, hc, bounds⟩ := word_bounds (D := D') ⟨g.pos, g.sites, g.cells⟩
    ⟨c.span, c.theta_theta, c.orbit, c.parity, c.linear⟩ t p u hm A gen stable 1 R 1 one_pos
  refine ⟨C + 1, r + 1, by positivity, ?_⟩
  filter_upwards [bounds] with i hi
  obtain ⟨pt, D₁, hd, aux⟩ := hi
  refine uniform_bound (isCompact_closedBall _ _) (reading D c V i) ?_ hd ?_
  · intro f s b
    filter_upwards [pt _ (single hA s b)] with N h
    rwa [reading_eq c V (v i N)]
  · filter_upwards [aux] with N h f s b
    rw [reading_eq c V (v i N)]
    exact h _ (single hA s b)

end LatticeCentre

#print axioms LatticeCentre.reading_eq
#print axioms LatticeCentre.single
#print axioms LatticeCentre.on_ball
