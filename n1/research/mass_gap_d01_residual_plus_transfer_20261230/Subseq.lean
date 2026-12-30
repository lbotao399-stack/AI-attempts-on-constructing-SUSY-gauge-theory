import MassLift.Plane

/-! Finite lists of readings at a fixed physical period. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}

def LateBound (x : ℕ → ℂ) : Prop := ∃ C : ℝ, ∀ᶠ N in atTop, ‖x N‖ ≤ C

theorem LateBound.select {x : ℕ → ℂ} (h : LateBound x) {p : ℕ → ℕ} (hp : StrictMono p) :
    LateBound (fun i => x (p i)) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,hp.tendsto_atTop.eventually hC⟩

theorem LateBound.mul {x y : ℕ → ℂ} (h : LateBound x) (k : LateBound y) :
    LateBound (fun i => x i * y i) := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨C,hC⟩ := k
  refine ⟨B*C,?_⟩
  filter_upwards [hB,hC] with i hi hj
  rw [norm_mul]
  exact mul_le_mul hi hj (norm_nonneg _) ((norm_nonneg _).trans hi)

theorem finite_limits {ι : Type} [Fintype ι] (x : ℕ → ι → ℂ)
    (h : ∀ j, LateBound (fun N => x N j)) :
    ∃ (p : ℕ → ℕ) (z : ι → ℂ), StrictMono p ∧
      ∀ j, Tendsto (fun i => x (p i) j) atTop (𝓝 (z j)) := by
  choose C hC using h
  let S := fun j => Metric.closedBall (0 : ℂ) (C j)
  have hc : IsCompact (Set.pi Set.univ S) :=
    isCompact_univ_pi fun j => isCompact_closedBall _ _
  have hn : ∀ᶠ N in atTop, x N ∈ Set.pi Set.univ S := by
    filter_upwards [eventually_all.2 hC] with N hN
    intro j _
    simpa only [S,Metric.mem_closedBall,dist_zero_right] using hN j
  obtain ⟨z,-,p,hp,hz⟩ := hc.tendsto_subseq' hn.frequently
  exact ⟨p,z,hp,tendsto_pi_nhds.1 hz⟩

theorem real_positive.select {x : ℕ → ℂ} (h : real_positive x)
    {p : ℕ → ℕ} (hp : StrictMono p) : real_positive (fun i => x (p i)) :=
  fun ε hε => hp.tendsto_atTop.eventually (h ε hε)

theorem real_positive.subsequence {x : ℕ → ℂ}
    (h : ∀ p : ℕ → ℕ, StrictMono p →
      ∃ q : ℕ → ℕ, StrictMono q ∧ real_positive (fun i => x (p (q i)))) :
    real_positive x := by
  intro ε hε
  by_contra hn
  have hf : ∃ᶠ n in atTop, ¬∃ r : ℝ, 0 ≤ r ∧ ‖x n - r‖ ≤ ε := by
    exact not_eventually.mp hn
  obtain ⟨p,hp,hbad⟩ := extraction_of_frequently_atTop hf
  obtain ⟨q,-,hq⟩ := h p hp
  obtain ⟨i,hi⟩ := (hq ε hε).exists
  exact hbad (q i) hi

#print axioms MassLift.LateBound
#print axioms MassLift.LateBound.select
#print axioms MassLift.LateBound.mul
#print axioms MassLift.finite_limits
#print axioms MassLift.real_positive.select
#print axioms MassLift.real_positive.subsequence

end MassLift
end
