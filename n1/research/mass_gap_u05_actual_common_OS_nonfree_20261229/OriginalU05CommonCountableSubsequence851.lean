import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Sequences
open Set Filter Topology
namespace XuGap.NativeSchwartz
theorem originalU05CommonCountableSubsequence851 {I : Type*} [Countable I]
    (W : ℕ → I → ℂ) (B : I → ℝ)
    (hB : ∀ n i, ‖W n i‖ ≤ B i) :
    ∃ (s : ℕ → ℕ) (w : I → ℂ), StrictMono s ∧
      (∀ i, ‖w i‖ ≤ B i) ∧ ∀ i, Tendsto (fun n => W (s n) i) atTop (𝓝 (w i)) := by
  let K : Set (I → ℂ) := univ.pi (fun i => Metric.closedBall 0 (B i))
  have hc : IsCompact K := isCompact_univ_pi fun i => isCompact_closedBall _ _
  have hw : ∀ n, W n ∈ K := by
    intro n i hi
    simpa [Metric.mem_closedBall,dist_zero_right] using hB n i
  obtain ⟨w,hw',s,hs,ht⟩ := hc.tendsto_subseq hw
  refine ⟨s,w,hs,?_,?_⟩
  · intro i
    have hx := hw' i (mem_univ i)
    simpa [Metric.mem_closedBall,dist_zero_right] using hx
  · exact fun i => (tendsto_pi_nhds.mp ht) i
theorem originalU05SameShiftedCutoff851 {I : Type*} [Countable I]
    (W : ℕ → ℕ → I → ℂ) (K : ℕ) (B : ℕ → ℕ → I → ℝ)
    (hB : ∀ i n l w, ‖W i (n+l*K) w‖ ≤ B i l w) :
    ∃ (s : ℕ → ℕ) (V : ℕ → ℕ → I → ℂ), StrictMono s ∧
      ∀ i l w, Tendsto (fun n => W i (s n + l*K) w) atTop (𝓝 (V i l w)) := by
  let X (n : ℕ) (j : ℕ × ℕ × I) := W j.1 (n+j.2.1*K) j.2.2
  obtain ⟨s,w,hs,hw,ht⟩ := originalU05CommonCountableSubsequence851 X
    (fun j => B j.1 j.2.1 j.2.2) (fun n j => hB j.1 n j.2.1 j.2.2)
  exact ⟨s,fun i l v => w (i,l,v),hs,fun i l v => ht (i,l,v)⟩
#print axioms originalU05CommonCountableSubsequence851
#print axioms originalU05SameShiftedCutoff851
end XuGap.NativeSchwartz
