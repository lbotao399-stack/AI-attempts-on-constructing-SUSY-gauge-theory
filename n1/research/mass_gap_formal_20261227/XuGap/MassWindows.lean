import XuGap.LevelScale
import XuGap.CapAverage

/-!
# Windows of invariant mass

The window follows the original cut before the boost. Its endpoints
are invariant under all the Lorentz transformations used on a vacuum
column. With a fixed relative lower edge, the windows in a block
are disjoint once the first index is large enough.
-/
noncomputable section
open MeasureTheory Real Filter Set Topology
namespace XuGap

def massSquare (p : ℝ × Spatial) := p.1^2 - ‖p.2‖^2

def massSlice (b : ℝ) (n : ℕ) :=
  {p : ℝ × Spatial | (b/(n:ℝ)^2)^2 < massSquare p ∧ massSquare p ≤ b^2}

theorem slice_measurable (b : ℝ) (n : ℕ) : MeasurableSet (massSlice b n) := by
  have hc : Continuous massSquare := by unfold massSquare; fun_prop
  exact (isOpen_lt continuous_const hc).measurableSet.inter
    (isClosed_le hc continuous_const).measurableSet

theorem slice_rotation (u v b : ℝ) (n : ℕ) (S : Set (ℝ × Spatial)) :
    turnSet u v (S ∩ massSlice b n) = turnSet u v S ∩ massSlice b n := by
  ext p
  simp only [turnSet,mem_preimage,mem_inter_iff,massSlice,mem_setOf_eq,massSquare,
    LinearIsometryEquiv.norm_map]

theorem slice_invariant {f : ℝ × Spatial → ℝ × Spatial}
    (h : ∀ p, massSquare (f p) = massSquare p) (b : ℝ) (n : ℕ) :
    f ⁻¹' massSlice b n = massSlice b n := by
  ext p
  simp only [mem_preimage,massSlice,mem_setOf_eq,h]

theorem slice_order {K : ℝ} (hk : 0 < K) {n j l : ℕ}
    (hn : 0 < n) (h : n^2 ≤ j) (h' : j < l) :
    Disjoint (massSlice (K*trialEnergy j) n) (massSlice (K*trialEnergy l) n) := by
  have ht : K*trialEnergy l < K*trialEnergy j/(n:ℝ)^2 := by
    rw [lt_div_iff₀ (by positivity : 0 < (n:ℝ)^2),mul_assoc]
    exact mul_lt_mul_of_pos_left (trialEnergy_separate h h') hk
  have he := pow_le_pow_left₀ (mul_pos hk (trialEnergy_pos l)).le ht.le 2
  exact Set.disjoint_left.mpr fun _ hp hq => (not_le_of_gt hp.1) (hq.2.trans he)

theorem slice_block (μ : Measure (ℝ × Spatial)) [IsFiniteMeasure μ] {K : ℝ}
    (hk : 0 < K) {n j : ℕ} (hn : 0 < n) (h : n^2 ≤ j) :
    (∑ k ∈ Finset.range (j+1), μ.real (massSlice (K*trialEnergy (j+k)) n)) ≤ μ.real univ := by
  let f (k : ℕ) := massSlice (K*trialEnergy (j+k)) n
  have hd : PairwiseDisjoint (↑(Finset.range (j+1)) : Set ℕ) f := by
    intro k _ l _ hkl
    rcases lt_or_gt_of_ne hkl with hk'|hl'
    · exact slice_order hk hn (by omega : n^2 ≤ j+k) (by omega : j+k < j+l)
    exact (slice_order hk hn (by omega : n^2 ≤ j+l) (by omega : j+l < j+k)).symm
  rw [← measureReal_biUnion_finset hd (fun _ _ => slice_measurable _ _)]
  exact measureReal_mono (subset_univ _)

theorem meanSmall_slice {Λ : Type*} (μ : Λ → Measure (ℝ × Spatial))
    [∀ l, IsFiniteMeasure (μ l)] {K C : ℝ} (hk : 0 < K) {n : ℕ} (hn : 0 < n)
    (h : ∀ l, (μ l).real univ ≤ C) :
    MeanSmall (fun l k => (μ l).real (massSlice (K*trialEnergy k) n)) := by
  refine levelMean_bounded (C := C) (fun _ _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (n^2)] with j hj
  exact fun l => (slice_block (μ l) hk hn hj).trans (h l)

#print axioms XuGap.slice_measurable
#print axioms XuGap.slice_rotation
#print axioms XuGap.slice_invariant
#print axioms XuGap.slice_order
#print axioms XuGap.slice_block
#print axioms XuGap.meanSmall_slice
end XuGap
