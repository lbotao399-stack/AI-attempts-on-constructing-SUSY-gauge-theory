import TwistedVacuum.Extraction

/-! Dominated convergence for the difference of two scalar shifts, with no limit of either shift assumed. -/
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
variable (e : Extraction q X)

theorem Extraction.local_zero (h : Close a b) (s : ℕ) :
    Tendsto (fun N => e.term a b N s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simp only [Function.comp_def]
  refine squeeze_zero' (Eventually.of_forall fun N => abs_nonneg _) ?_
    (h.scaled_zero (q := q) s)
  filter_upwards [eventually_ge_atTop s] with N hN
  rw [term,if_pos hN,abs_sub_comm]
  exact e.bound s N _ _

theorem Extraction.both_zero (ha : Close a b) (hp : Close p r) (s : ℕ) :
    Tendsto (fun N => e.term a p N s - e.term b r N s) atTop (𝓝 0) := by
  have hv := (e.local_zero ha s).sub (e.local_zero hp s)
  rw [sub_zero] at hv
  exact hv.congr' (Eventually.of_forall fun N => by
    simp only [term]
    split <;> ring)

theorem Extraction.limit (ha : Close a b) (hp : SeamBound q a p)
    (hr : SeamBound q b r) (h : CommonStep q p r) :
    Tendsto (fun N => e.sum a p N - e.sum b r N) atTop (𝓝 0) := by
  have hv := magnetic_close ha hp hr h
  have hs : Summable (fun s => q.cap s + q.cap s) :=
    q.cap_summable.add q.cap_summable
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun N s => e.term a p N s - e.term b r N s) (g := fun _ => 0)
    hs (e.both_zero ha hv) (Eventually.of_forall fun N s => by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (e.majorant hp N s) (e.majorant hr N s)))
  rw [tsum_zero] at ht
  apply ht.congr'
  filter_upwards with N
  rw [(e.summable hp N).tsum_sub (e.summable hr N),e.finite,e.finite]

#print axioms TwistedVacuum.Extraction.local_zero
#print axioms TwistedVacuum.Extraction.both_zero
#print axioms TwistedVacuum.Extraction.limit

end TwistedVacuum
end
