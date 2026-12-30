import TwistedVacuum.Agreement
import TwistedVacuum.Line
import TwistedVacuum.Cover

/-! Separate a change of seam with inputs held fixed from a change of inputs on one holomorphic line. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped BigOperators
variable {X : ℕ → ℕ → Type} [∀ s N, NormedAddCommGroup (X s N)]
variable [∀ s N, NormedSpace ℂ (X s N)]
variable {q : Scale} {a b p r : Arrays X}

def SeamSteps (q : Scale) (a p : Arrays X) : Prop :=
  (∀ N, Cover q N (a N N) (p N N)) ∧
  ∀ s N, s < N → ∃ y : X s N, Cover q s (a s N) y ∧
    Line (q.loss s) (dist (a (s+1) N) (p (s+1) N)) y (p s N)

theorem SeamSteps.winding (h : SeamSteps q a p) : SeamBound q a p where
  bare N := (h.1 N).decay
  step s N hn := by
    obtain ⟨y,hy,hl⟩ := h.2 s N hn
    exact (dist_triangle _ y _).trans (add_le_add hy.decay
      (hl.estimate (q.loss_pos _).le dist_nonneg))

def PairSteps (q : Scale) (u : ℕ → ℕ → ℝ) (p r : Arrays X) : Prop :=
  ∀ s, ∃ C : ℝ, 0 ≤ C ∧ ∀ N, s + 1 < N →
    Line (q.loss s) (dist (p (s+1) N) (r (s+1) N) + C * (u s N + u (s+1) N))
      (p s N) (r s N)

theorem PairSteps.common {u : ℕ → ℕ → ℝ} (h : PairSteps q u p r) (hf : Feedback u) :
    CommonStep q p r := by
  intro s
  obtain ⟨C,hC,hline⟩ := h s
  refine ⟨fun N => q.loss s * (C * (u s N + u (s+1) N)),?_,?_⟩
  · simpa only [add_zero,mul_zero] using
      (((hf.zero s).add (hf.zero (s+1))).const_mul C).const_mul (q.loss s)
  filter_upwards [eventually_gt_atTop (s+1)] with N hn
  rw [← mul_add]
  exact (hline N hn).estimate (q.loss_pos _).le
    (add_nonneg dist_nonneg (mul_nonneg hC (add_nonneg (hf.1 s N) (hf.1 _ N))))

#print axioms TwistedVacuum.SeamSteps
#print axioms TwistedVacuum.SeamSteps.winding
#print axioms TwistedVacuum.PairSteps
#print axioms TwistedVacuum.PairSteps.common

end TwistedVacuum
end
