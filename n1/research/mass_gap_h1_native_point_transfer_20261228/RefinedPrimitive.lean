import D4Bridge.RefinedSlices
import D4Bridge.FixedRadius

/-! Use the two variations of the same fixed primitive. Both are limits
on the physical unit slice, with a common enlarged polynomial bound. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {u : WeylPair} {e : GapScale}
    {D : ℝ → H →L[ℂ] H}

theorem fine_primitive (r : fineOdd Z) {χ : CompactTransfer} {R : ℝ}
    (p : TransferPatch χ (spinRay u) R) (a : FixedPrimitive Z u D) :
    Z.shell.read χ.test D ∈ fixedRadius H 3 (5/2) := by
  obtain ⟨d,hd,hg⟩ := patch_divide χ _ p.admissible
  obtain ⟨m,C,g⟩ := a.inner.1.growth
  obtain ⟨n,F,k⟩ := a.inner.2.growth
  obtain ⟨B,hB,b⟩ := r d R p.pos (fun j hj => p.bdd j (hg j hj)) a.r (max m n) (max C F)
  have hq := b physicalUnit _ _ ((Z.reference_pair u).1.variation a.original)
    ((Z.reference_pair a.v).1.variation a.rotated)
    (g.enlarge (le_max_left m n) (le_max_left C F)) a.inner.1
    (fun E he hu => ⟨a.frame.boost ⟨E,he,hu⟩,a.weight.left _⟩)
  have hv := b physicalUnit _ _ ((Z.reference_pair u).2.variation a.original)
    ((Z.reference_pair a.v).2.variation a.rotated)
    (k.enlarge (le_max_right m n) (le_max_right C F)) a.inner.2
    (fun E he hu => ⟨a.frame.boost ⟨E,he,hu⟩,a.weight.right _⟩)
  have h := fineEven_of_variations (Z:=Z) a.frame.lab hd hq hv
  refine ⟨4*B,by positivity,fun s hs ht => ?_⟩
  filter_upwards [self_mem_nhdsWithin,h s hs ht] with E he hb
  rw [Z.reference_read χ D he] at hb
  exact hb

#print axioms XuGap.NativeSchwartz.fine_primitive
end XuGap.NativeSchwartz
