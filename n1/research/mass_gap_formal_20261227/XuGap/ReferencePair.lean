import XuGap.ReferenceScale

/-!
# Exact change of units for the limit of the physical polynomials

The dyadic filters and integer band choices can be different in
the two constructions. The approximating products coincide termwise.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} (e : GapScale) {D F : ℝ → H →L[ℂ] H} {r : ℝ} {p q : Bool}
  {x y : Spatial} {b : ContDiffBump (0:ℝ)}
  (d : FieldApprox X physicalUnit r p D) (f : FieldApprox X physicalUnit r q F)

include d f in
theorem FieldApprox.reference_pair (hr : 0 ≤ r)
    (hd : CoherentSlice S physicalUnit D) (hf : CoherentSlice S physicalUnit F)
    (hs : 6*(r+b.rOut) < ‖y-x‖) (c : ℝ) :
    S.atPair e x y (fun b => D (b*e)) (fun b => F (b*e)) c =
      S.atPair physicalUnit ((e:ℝ)⁻¹ • x) ((e:ℝ)⁻¹ • y) D F (c*e) := by
  have ht : 6*(r+b.rOut) < ‖(e:ℝ)⁻¹ • y - (e:ℝ)⁻¹ • x‖ := by
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr e.property.1.le)]
    exact hs.trans_le (GapScale.enlarges e (norm_nonneg _))
  have hp := (d.toScale e hr hd).pair_limit (f.toScale e hr hf) hs c
  refine tendsto_nhds_unique (hp.congr' (Eventually.of_forall fun n => ?_)) (d.pair_limit f ht (c*e))
  simp only [FieldApprox.toScale]
  rw [CoreField.reference_corner e,CoreField.reference_place e,CoreField.reference_place e]

#print axioms XuGap.FieldApprox.reference_pair

end XuGap
