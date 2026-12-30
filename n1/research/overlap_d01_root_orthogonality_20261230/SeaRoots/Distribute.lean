import SeaRoots.Signed

/-! Finite sums can be expanded on either leg before or after the one physical integration. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)


include hs in
theorem mixed_add_left {f w v : Family s} (hf : Continuous f) (hw : Continuous w)
    (hv : Continuous v) : mixed s (f+w) v = mixed s f v + mixed s w v := by
  have e : weight s (f+w) v = fun U => weight s f v U + weight s w v U := by
    ext1 U
    simp only [weight,Pi.add_apply,pairing,add_dotProduct,mul_add]
  rw [mixed,e,integral_add (weight_ok hs hf hv) (weight_ok hs hw hv),add_div]
  rfl

include hs in
theorem mixed_add_right {f w v : Family s} (hf : Continuous f) (hw : Continuous w)
    (hv : Continuous v) : mixed s f (w+v) = mixed s f w + mixed s f v := by
  have e : weight s f (w+v) = fun U => weight s f w U + weight s f v U := by
    ext1 U
    simp only [weight,Pi.add_apply,pairing,star_add,Matrix.mulVec_add,dotProduct_add,mul_add]
  rw [mixed,e,integral_add (weight_ok hs hf hw) (weight_ok hs hf hv),add_div]
  rfl

variable {ι : Type*}

theorem sum_cont (I : Finset ι) {f : ι → Family s} (hf : ∀ i, Continuous (f i)) :
    Continuous (∑ i ∈ I, f i) := by
  have e : (∑ i ∈ I, f i) = (fun U => ∑ i ∈ I, f i U) := by
    ext1 U; rw [Finset.sum_apply]
  rw [e]
  exact continuous_finset_sum I (fun i _ => hf i)

include hs in
theorem mixed_sum_left (I : Finset ι) {f : ι → Family s} {v : Family s}
    (hf : ∀ i, Continuous (f i)) (hv : Continuous v) :
    mixed s (∑ i ∈ I, f i) v = ∑ i ∈ I, mixed s (f i) v := by
  induction I using Finset.induction_on with
  | empty => simp [mixed,weight,pairing]
  | @insert a J ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,mixed_add_left hs (hf a)
      (sum_cont J hf) hv,ih]

include hs in
theorem mixed_sum_right (I : Finset ι) {f : Family s} {v : ι → Family s}
    (hf : Continuous f) (hv : ∀ i, Continuous (v i)) :
    mixed s f (∑ i ∈ I, v i) = ∑ i ∈ I, mixed s f (v i) := by
  induction I using Finset.induction_on with
  | empty => simp [mixed,weight,pairing]
  | @insert a J ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,mixed_add_right hs hf (hv a)
      (sum_cont J hv),ih]

#print axioms XuGap.SeaRoots.mixed_add_left
#print axioms XuGap.SeaRoots.mixed_add_right
#print axioms XuGap.SeaRoots.sum_cont
#print axioms XuGap.SeaRoots.mixed_sum_left
#print axioms XuGap.SeaRoots.mixed_sum_right

end XuGap.SeaRoots
