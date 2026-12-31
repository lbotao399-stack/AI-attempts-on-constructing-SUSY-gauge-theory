import PairedWords.Region
import PairedWords.OrderedTests

/-! The period margin gives compact support and leaves room for independent changes in each slot. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}

variable {i : ℕ} {δ : ℝ} {w : Word}

theorem compact_support (hw : Inside tr i δ w) {p : Mark} (hp : p ∈ w) :
    HasCompactSupport p.2 := by
  let R := tr.side i / 2 - δ
  have b : IsCompact (Set.univ.pi fun _ : Fin 4 => Set.Icc (-R) R) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  refine (b.image (PiLp.continuous_equiv_symm 2 (fun _ : Fin 4 => ℝ))).of_isClosed_subset
    (isClosed_tsupport _) ?_
  exact fun x hx => ⟨x,fun μ _ => abs_le.mp (hw p hp x hx μ),rfl⟩

theorem region_inside (hw : Inside tr i δ w) {p : Mark} (hp : p ∈ w)
    {x : E4} (hx : x ∈ region p.2 (δ/4)) (μ : Fin 4) :
    |x μ| ≤ tr.side i / 2 - δ/2 := by
  obtain ⟨y,hy,z,hz,rfl⟩ := hx
  change |y μ + z μ| ≤ _
  have h : ‖z‖ ≤ δ/4 := by simpa [Metric.mem_closedBall] using hz
  have hm := (PiLp.norm_apply_le z μ).trans h
  rw [Real.norm_eq_abs] at hm
  apply le_trans (abs_add_le _ _)
  linarith [hw p hp y hy μ,norm_nonneg z]

theorem region_sep {p q : Mark} (h : Sep δ p q)
    {x y : E4} (hx : x ∈ region p.2 (δ/4)) (hy : y ∈ region q.2 (δ/4)) :
    δ/2 ≤ ‖x - y‖ := by
  obtain ⟨a,ha,v,hv,rfl⟩ := hx
  obtain ⟨b,hb,u,hu,rfl⟩ := hy
  have hv' : ‖v‖ ≤ δ/4 := by simpa [Metric.mem_closedBall] using hv
  have hu' : ‖u‖ ≤ δ/4 := by simpa [Metric.mem_closedBall] using hu
  have m := norm_sub_le (a+v-(b+u)) (v-u)
  rw [show a+v-(b+u)-(v-u) = a-b by abel] at m
  linarith [norm_sub_le v u,h a ha b hb]

#print axioms PairedWords.compact_support
#print axioms PairedWords.region_inside
#print axioms PairedWords.region_sep

end PairedWords
end
