import TwistedVacuum.Envelope

/-! Transport a strict eventual upper bound down finitely many fixed levels. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped BigOperators
variable {X : ℕ → ℕ → Type} [∀ s N, PseudoMetricSpace (X s N)]
variable {q : Scale}
variable {a b p r : Arrays X}

def Upper (f : ℕ → ℝ) (x : ℝ) : Prop := ∀ y > x, ∀ᶠ N in atTop, f N < y

theorem CommonStep.descend (h : CommonStep q p r) (s K : ℕ) (hle : s ≤ K)
    {x : ℝ} (hu : Upper (scaled q p r K) x) : Upper (scaled q p r s) x := by
  induction hle using Nat.decreasingInduction with
  | self => exact hu
  | of_succ s _ ih =>
    intro y hy
    obtain ⟨z,hxz,hzy⟩ := exists_between hy
    obtain ⟨e,he,hstep⟩ := h.scaled_step s
    filter_upwards [ih z hxz,hstep,he.eventually (gt_mem_nhds (sub_pos.mpr hzy))]
      with N h₁ h₂ h₃
    linarith

theorem high_level (ha : Close a b) (hp : SeamBound q a p) (hr : SeamBound q b r) (K : ℕ) :
    Upper (scaled q p r K) (2 * q.cap K) := by
  intro y hy
  have ht : Tendsto (scaled q a b K) atTop (𝓝 0) := ha.scaled_zero K
  filter_upwards [eventually_ge_atTop K,ht.eventually (gt_mem_nhds (sub_pos.mpr hy))]
    with N hN he
  have htri : dist (p K N) (r K N) ≤
      dist (a K N) (p K N) + dist (a K N) (b K N) + dist (b K N) (r K N) := by
    rw [dist_comm (a K N) (p K N)]
    exact (dist_triangle _ (b K N) _).trans (add_le_add_right (dist_triangle _ (a K N) _) _)
  have hw := mul_le_mul_of_nonneg_left htri (q.weight_pos K).le
  unfold scaled at *
  linarith [hp.cap K N hN,hr.cap K N hN]

theorem fixed_level (ha : Close a b) (hp : SeamBound q a p) (hr : SeamBound q b r)
    (h : CommonStep q p r) (s : ℕ) : Tendsto (scaled q p r s) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨K,hle,hsmall⟩ := ((eventually_ge_atTop s).and
    (q.cap_zero.eventually (gt_mem_nhds (half_pos he)))).exists
  have hu := h.descend s K hle (high_level ha hp hr K)
  filter_upwards [hu ε (by linarith)] with N hN
  have hn : 0 ≤ scaled q p r s N := mul_nonneg (q.weight_pos _).le dist_nonneg
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  exact hN

theorem magnetic_close (ha : Close a b) (hp : SeamBound q a p) (hr : SeamBound q b r)
    (h : CommonStep q p r) : Close p r := by
  intro s
  refine squeeze_zero' (Eventually.of_forall fun N => dist_nonneg) ?_
    (fixed_level ha hp hr h s)
  exact Eventually.of_forall fun N => le_mul_of_one_le_left dist_nonneg
    ((q.one s).trans (q.le_weight s))

#print axioms TwistedVacuum.Upper
#print axioms TwistedVacuum.CommonStep.descend
#print axioms TwistedVacuum.high_level
#print axioms TwistedVacuum.fixed_level
#print axioms TwistedVacuum.magnetic_close

end TwistedVacuum
end
