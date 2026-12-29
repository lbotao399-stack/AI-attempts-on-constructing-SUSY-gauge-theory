import Mathlib.Data.Real.Cardinality
import EdgeSymbol

/-!
# A separable orbit contains arbitrarily close triples

The indexing map need not be continuous or measurable. No separability
of the ambient Hilbert space is used.
-/
noncomputable section
open TopologicalSpace Set
namespace XuGap

theorem close_triple {L X : Type*} [TopologicalSpace L] [Nonempty L]
    [SeparableSpace L] [PseudoMetricSpace X] (W : L → X) (hw : Continuous W)
    (g : ℝ → L) {r : ℝ} (hr : 0 < r) :
    ∃ a b c : ℝ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      dist (W (g a)) (W (g b)) < r ∧ dist (W (g b)) (W (g c)) < r := by
  let d := denseSeq L
  let U (i : ℕ) := {t : ℝ | dist (W (g t)) (W (d i)) < r/2}
  have cover : (Set.univ : Set ℝ) ⊆ ⋃ i, U i := by
    intro t _
    have op := (Metric.isOpen_ball (x := W (g t)) (ε := r/2)).preimage hw
    obtain ⟨i, hi⟩ := (denseRange_denseSeq L).exists_mem_open op
      ⟨g t, Metric.mem_ball_self (half_pos hr)⟩
    exact mem_iUnion.mpr ⟨i, by change dist _ _ < _; rw [dist_comm]; exact hi⟩
  have inf : ∃ i, (U i).Infinite := by
    by_contra! fin
    have hh := (countable_iUnion fun i => (show (U i).Finite from not_not.mp (fin i)).countable).mono cover
    exact not_countable (α := ℝ) (Set.countable_univ_iff.mp hh)
  obtain ⟨i,hi⟩ := inf
  obtain ⟨a,ha⟩ := hi.nonempty
  obtain ⟨b,hb,hba⟩ := (hi.diff (finite_singleton a)).nonempty
  obtain ⟨c,hc,hc'⟩ := (hi.diff (finite_singleton a |>.insert b)).nonempty
  have near (u v : ℝ) (hu : u ∈ U i) (hv : v ∈ U i) : dist (W (g u)) (W (g v)) < r := by
    have hh := dist_triangle (W (g u)) (W (d i)) (W (g v))
    rw [dist_comm (W (d i))] at hh
    unfold U at hu hv
    simp only [mem_setOf_eq] at hu hv
    linarith
  exact ⟨a,b,c, (show b ≠ a from hba).symm,
    fun h => hc' (Or.inr h.symm), fun h => hc' (Or.inl h.symm), near a b ha hb, near b c hb hc⟩

#print axioms XuGap.close_triple
end XuGap
