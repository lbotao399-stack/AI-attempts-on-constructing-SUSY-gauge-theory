import SeaGeometry.Hermitian

/-! Sesquilinear expansion of integrated prices. All rows in a term use the same field, the same sea and the same divisor. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

variable {ι κ : Type*}

theorem scaled_pair (z b : ℂ) (f w : Family s) :
    balanced s (z • f) (b • w) = z * star b * balanced s f w := by
  simp only [balanced,mixed_scale,star_mul,star_star]
  ring

include hs in
theorem sum_first (I : Finset ι) {f : ι → Family s} {w : Family s}
    (hf : ∀ i, Continuous (f i)) (hw : Continuous w) :
    balanced s (∑ i ∈ I, f i) w = ∑ i ∈ I, balanced s (f i) w := by
  simp only [balanced,mixed_sum_left hs I hf hw,mixed_sum_right hs I hw hf,
    Complex.star_def,map_sum,← Finset.sum_div,Finset.sum_add_distrib]

include hs in
theorem sum_last (I : Finset ι) {f : Family s} {w : ι → Family s}
    (hf : Continuous f) (hw : ∀ i, Continuous (w i)) :
    balanced s f (∑ i ∈ I, w i) = ∑ i ∈ I, balanced s f (w i) := by
  rw [swap,sum_first hs I hw hf,Complex.star_def,map_sum]
  exact Finset.sum_congr rfl fun i _ => (swap (w i) f).symm

include hs in
theorem expand (I : Finset ι) (J : Finset κ) {f : ι → Family s} {w : κ → Family s}
    (hf : ∀ i, Continuous (f i)) (hw : ∀ j, Continuous (w j)) (c : ι → ℂ) (d : κ → ℂ) :
    balanced s (∑ i ∈ I, c i • f i) (∑ j ∈ J, d j • w j) =
      ∑ i ∈ I, ∑ j ∈ J, c i * star (d j) * balanced s (f i) (w j) := by
  have hc := fun i => scale_cont (c i) (hf i)
  have hd := fun j => scale_cont (d j) (hw j)
  rw [sum_first hs I hc (sum_cont J hd)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_last hs J (hc i) hd]
  exact Finset.sum_congr rfl fun j _ => scaled_pair _ _ _ _

#print axioms XuGap.SeaGeometry.scaled_pair
#print axioms XuGap.SeaGeometry.sum_first
#print axioms XuGap.SeaGeometry.sum_last
#print axioms XuGap.SeaGeometry.expand

end XuGap.SeaGeometry
