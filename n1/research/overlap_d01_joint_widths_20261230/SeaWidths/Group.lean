import SeaWidths.Aggregate

/-! Collapse a finite list by the original site and open color. The key can repeat arbitrarily within and across widths. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaWidths

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {ι : Type*} (I : Finset ι) {x : ι → Family s}
variable {k : ι → Label s.reference.geometry.n}

def grouped {ι : Type*} {n : ℕ} [NeZero n] (I : Finset ι) (k : ι → Label n)
    (d : ι → ℝ) : ℝ :=
  ∑ a ∈ I.image k, (∑ i ∈ I.filter (fun i => k i = a), d i)^2

include hs in
theorem group_price (hx : ∀ i, Continuous (x i)) (h : ∀ i ∈ I, Rooted (k i) (x i)) :
    budget s (∑ i ∈ I, x i) =
      ∑ a ∈ I.image k, budget s (∑ i ∈ I.filter (fun i => k i = a), x i) := by
  have e : (∑ i ∈ I, x i) =
      ∑ a ∈ I.image k, ∑ i ∈ I.filter (fun i => k i = a), x i :=
    (Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem k) x).symm
  rw [e]
  apply price_split hs _ Function.injective_id
  · exact fun _ => sum_cont _ hx
  · intro a
    apply same_root
    intro i hi
    obtain ⟨hi,hk⟩ := Finset.mem_filter.mp hi
    exact hk ▸ h i hi

include hs in
theorem grouped_le (hx : ∀ i, Continuous (x i)) (h : ∀ i ∈ I, Rooted (k i) (x i))
    (c : ι → ℂ) {p : ι → ℝ} (hp : ∀ i ∈ I, budget s (x i) ≤ p i) :
    budget s (∑ i ∈ I, c i • x i) ≤ grouped I k (fun i => ‖c i‖ * Real.sqrt (p i)) := by
  rw [group_price hs I (k:=k) (x:=fun i => c i • x i)
    (fun i => scale_cont _ (hx i)) (fun i hi => scaled _ (h i hi))]
  apply Finset.sum_le_sum
  intro a _
  exact weighted hs _ hx c (fun i hi => hp i (Finset.mem_filter.mp hi).1)

#print axioms XuGap.SeaWidths.grouped
#print axioms XuGap.SeaWidths.group_price
#print axioms XuGap.SeaWidths.grouped_le

end XuGap.SeaWidths
