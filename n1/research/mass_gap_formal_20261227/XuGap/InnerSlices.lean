import XuGap.SpinTurnInner

/-!
# A local polynomial criterion for the odd inner variations

The variation is always that of the entire compressed even field.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {r R j : ℝ} {m : ℕ}
    {D F Y : GapScale → ℝ → H →L[ℂ] H} {u : WeylPair}

structure InnerSlices (X : ContinuumSector S L ι) (r : ℝ) (u : WeylPair)
    (D : GapScale → ℝ → H →L[ℂ] H) : Prop where
  left : UniformSlice X r true (X.innerQ u D)
  right : UniformSlice X r true (X.innerBar u D)

variable {v : WeylPair} (a : InnerSlices X r u D) (b : InnerSlices X r u F)

include a in
theorem InnerSlices.congr (h : ∀ e c, 0 < c → D e c = F e c) :
    InnerSlices X r u F := by
  constructor
  · exact a.left.congr (by
      intro e c hc
      rw [ContinuumSector.innerQ,ContinuumSector.innerQ,variationSlice,variationSlice,h e c hc])
  exact a.right.congr (by
    intro e c hc
    rw [ContinuumSector.innerBar,ContinuumSector.innerBar,variationSlice,variationSlice,h e c hc])

include a b in
theorem InnerSlices.add : InnerSlices X r u (D+F) := by
  refine ⟨(a.left.add b.left).congr ?_,(a.right.add b.right).congr ?_⟩ <;>
    intros <;> simp only [ContinuumSector.innerQ,ContinuumSector.innerBar,variationSlice,
      Pi.add_apply,map_add]

include a b in
theorem InnerSlices.sub : InnerSlices X r u (D-F) := by
  refine ⟨(a.left.sub b.left).congr ?_,(a.right.sub b.right).congr ?_⟩ <;>
    intros <;> simp only [ContinuumSector.innerQ,ContinuumSector.innerBar,variationSlice,
      Pi.sub_apply,map_sub]

include a in
theorem InnerSlices.scale (z : ℂ) : InnerSlices X r u (z • D) := by
  refine ⟨(a.left.scale z).congr ?_,(a.right.scale z).congr ?_⟩ <;>
    intros <;> simp only [ContinuumSector.innerQ,ContinuumSector.innerBar,variationSlice,
      Pi.smul_apply,map_smul]

#print axioms XuGap.InnerSlices.congr
#print axioms XuGap.InnerSlices.add
#print axioms XuGap.InnerSlices.sub
#print axioms XuGap.InnerSlices.scale

end XuGap
