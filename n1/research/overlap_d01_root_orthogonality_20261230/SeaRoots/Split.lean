import SeaRoots.Cross
import SeaRoots.Distribute

/-! Only the equal labels survive. Both arguments may be different sums, with no product assumption on their gauge dependence. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)


variable {ι : Type*} {k : ι → Label s.reference.geometry.n}

include hs in
theorem mixed_split (I : Finset ι) (hk : Function.Injective k)
    {f w : ι → Family s} (hf : ∀ i, Continuous (f i)) (hw : ∀ i, Continuous (w i))
    (rf : ∀ i, Rooted (k i) (f i)) (rw : ∀ i, Rooted (k i) (w i)) :
    mixed s (∑ i ∈ I, f i) (∑ i ∈ I, w i) = ∑ i ∈ I, mixed s (f i) (w i) := by
  rw [mixed_sum_left hs I hf (sum_cont I hw)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mixed_sum_right hs I (hf i) hw]
  apply Finset.sum_eq_single_of_mem i hi
  intro j _ hj
  exact crossed hs (hk.ne (Ne.symm hj)) (rf i) (rw j)

include hs in
theorem physical_split (I : Finset ι) (hk : Function.Injective k)
    {f w : ι → Family s} (hf : ∀ i, Continuous (f i)) (hw : ∀ i, Continuous (w i))
    (rf : ∀ i, Rooted (k i) (f i)) (rw : ∀ i, Rooted (k i) (w i)) :
    physical s (∑ i ∈ I, f i) (∑ i ∈ I, w i) = ∑ i ∈ I, physical s (f i) (w i) := by
  simp only [original hs,mixed_split hs I hk hf hw rf rw,Finset.sum_neg_distrib]

include hs in
theorem price_split (I : Finset ι) (hk : Function.Injective k)
    {f : ι → Family s} (hf : ∀ i, Continuous (f i))
    (rf : ∀ i, Rooted (k i) (f i)) :
    budget s (∑ i ∈ I, f i) = ∑ i ∈ I, budget s (f i) := by
  rw [← mixed_diag hs (sum_cont I hf),mixed_split hs I hk hf hf rf rf,Complex.re_sum]
  exact Finset.sum_congr rfl (fun i _ => mixed_diag hs (hf i))

#print axioms XuGap.SeaRoots.mixed_split
#print axioms XuGap.SeaRoots.physical_split
#print axioms XuGap.SeaRoots.price_split

end XuGap.SeaRoots
