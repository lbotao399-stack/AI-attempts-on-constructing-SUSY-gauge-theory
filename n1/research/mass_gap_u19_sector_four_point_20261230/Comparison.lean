import SectorFourth.Short
import LatticeDag.Ordered.MassZero

/-! Transport the selected limit itself between separated correlation functions along the same periods and cutoffs. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
variable {P : Programme}
open LatticeDag LatticeDag.Ordered LatticeDag.BoundsSplit
variable {tr tr' : Trajectory} {R : Renormalization tr} {R' : Renormalization tr'}

theorem disjoint_times {k : ℕ} {f : Fin k → Test} (h : TimeOrdered f) : Xi.Sp f := by
  refine ⟨h.1,?_⟩
  intro i j hn
  rw [Set.disjoint_left]
  intro x hi hj
  cases lt_or_gt_of_ne hn with
  | inl l => exact (h.2 i j l x hi x hj).false
  | inr l => exact (h.2 j i l x hj x hi).false

theorem compared_corr (h : Near tr (Xi.corrA R) (Xi.corrA R'))
    (s : Selection R) {k : ℕ} (v : Fin k → Label) (f : Fin k → Test) (hf : TimeOrdered f) :
    ∀ᶠ i in atTop, Tendsto (fun N =>
      R.corr (s.p i) (s.c N) v f - R'.corr (s.p i) (s.c N) v f) atTop (𝓝 0) := by
  let w := fun j => (v j,f j)
  have hl := h (List.ofFn w) ((Xi.sepA_tests w).mpr (disjoint_times hf))
  filter_upwards [s.hp.tendsto_atTop.eventually hl] with i hi
  have ht := hi.comp s.hc.tendsto_atTop
  simpa only [w,Function.comp_def,Xi.corrA_ofFn] using ht

def referenceSelection (s : Selection R) (h : Near tr (Xi.corrA R) (Xi.corrA R')) :
    Selection R' where
  p := s.p
  c := s.c
  hp := s.hp
  hc := s.hc
  S := s.S
  limit := by
    obtain ⟨box,hb⟩ := s.limit
    refine ⟨box,?_⟩
    intro k v f hf
    refine ⟨?_,(hb k v f hf).2⟩
    filter_upwards [(hb k v f hf).1,compared_corr h s v f hf] with i hi hm
    have hl := hi.sub hm
    rw [sub_zero] at hl
    exact hl.congr fun N => sub_sub_cancel (R.corr (s.p i) (s.c N) v f) _

#print axioms SectorFourth.disjoint_times
#print axioms SectorFourth.compared_corr
#print axioms SectorFourth.referenceSelection

end SectorFourth
end
