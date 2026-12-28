import XuGap.SliceMove

/-!
# Matrix elements of the two projected translation waves
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

theorem ContinuumSector.read_origin (a : ι) (z : Momentum)
    (u v : S.resolution.smooth) :
    (X.fields.form a).read 0 (S.translate (-z) u) (S.translate (-z) v) =
      (X.fields.form a).read z u v := by
  simpa using X.translate a z (-z) u v

theorem ContinuumSector.slice_read (a : ι) (e : GapScale) (j : ℕ) (t : ℝ) (x : Spatial)
    (u v : H) :
    ⟪u,spatialBlock S (originOp (X.fields.form a)) e j 0 t x v⟫_ℂ =
      ((↑((e:ℝ)⁻¹^5) : ℂ)) * (X.fields.form a).read (scaledPosition e t x)
        (S.sliceInput e j u) (S.lowInput e v) := by
  have he := e.property.1
  have h : (1+((0:ℕ):ℝ)) * e ≤ (1+(j:ℝ)) * e :=
    mul_le_mul_of_nonneg_right (by simp) he.le
  rw [spatialBlock,S.slice_as_left e j t x,S.slice_as_move e 0 (-t) (-x),
    scaledPosition_neg,fifth,Nat.cast_zero,add_zero]
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply]
  rw [← (S.rescale e).band_self,← neg_neg (scaledPosition e t x),← S.move_inner]
  simp only [neg_neg]
  rw [inner_smul_right,originOp,physicalPoint_element,S.cut_move_band _ _ _ _ le_rfl,
    S.cut_move_band _ _ _ _ h,S.slice_origin,X.read_origin]

theorem ContinuumSector.profile_value (a : ι) (e : GapScale) (b : ContDiffBump (0:Spatial))
    {r : ℝ} (w : ShortSeed r) (j : ℕ) (t s : ℝ) (x : Spatial) (u v : H) :
    (e:ℝ)⁻¹^4 • (scaledTest e b w.f w.support t (scaledPosition e s x) *
      (X.fields.form a).read (scaledPosition e s x) (S.sliceInput e j u) (S.lowInput e v)) =
    w.f (s-t) * ⟪u,(b.normed volume x •
      spatialBlock S (originOp (X.fields.form a)) e j 0 s x) v⟫_ℂ := by
  have he := e.property.1
  have p : spatialPart (scaledPosition e s x) = (e:ℝ)⁻¹ • x := rfl
  have q : timePart (scaledPosition e s x) = (e:ℝ)⁻¹ * s := rfl
  change (e:ℝ)⁻¹^4 • (scaleProfile e b w.f t (scaledPosition e s x) * _) = _
  rw [scaleProfile,p,q,smul_inv_smul₀ he.ne',mul_inv_cancel_left₀ he.ne',
    ContinuousLinearMap.smul_apply,← Complex.coe_smul (b.normed volume x),inner_smul_right,X.slice_read,
    ← Complex.coe_smul,← Complex.coe_smul,smul_eq_mul,smul_eq_mul]
  push_cast
  ring

#print axioms XuGap.ContinuumSector.read_origin
#print axioms XuGap.ContinuumSector.slice_read
#print axioms XuGap.ContinuumSector.profile_value

end XuGap
