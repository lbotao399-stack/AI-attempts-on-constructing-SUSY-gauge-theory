import XuGap.SmallMaximum

/-!
# The full energy cutoff fixes the vacuum and the timelike cutoff kills it
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {G : Superalgebra D} {o : D}
  {B P : ℝ → H →L[ℂ] H} {r : EnergyCut (G.P 0) B}

theorem Superalgebra.vacuum_momentum (h : G.P 0 o = 0) (i : Fin 4) : G.P i o = 0 := by
  have b (j k : Fin 2) : bispinor G.P j k o = 0 := by
    have a := DFunLike.congr_fun (G.mixed j k) o
    rw [LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,
      (G.vacuum o h k).2,(G.vacuum o h j).1,map_zero,map_zero,zero_add,
      LinearMap.smul_apply] at a
    exact (smul_eq_zero.mp a.symm).resolve_left two_ne_zero
  rw [← pauliRead_bispinor G.P i]
  unfold pauliRead
  split_ifs <;> simp [b]

theorem JointInterior.cutoffs (a : JointInterior G r P) (h : G.P 0 o = 0)
    {E : ℝ} (he : 0 < E) : B E o = (o:H) ∧ P E o = 0 := by
  have hb : B E o = (o:H) := by
    have k := r.high E he.le o
    rw [h,Submodule.coe_zero,map_zero,sub_zero,norm_zero] at k
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right k he))).symm
  refine ⟨hb,(a.kernel he _).mpr ?_⟩
  rw [show r.core he.le o = o from Subtype.ext hb]
  simp [massOperator,pow_two,Superalgebra.vacuum_momentum h]

theorem JointInterior.distinct (a : JointInterior G r P) (h : G.P 0 o = 0)
    (ho : (o:H) ≠ 0) {E : ℝ} (he : 0 < E) : B E ≠ P E := by
  obtain ⟨hb,hp⟩ := a.cutoffs h he
  intro eq
  exact ho (hb.symm.trans ((congrArg (fun Z : H →L[ℂ] H => Z o) eq).trans hp))

#print axioms XuGap.Superalgebra.vacuum_momentum
#print axioms XuGap.JointInterior.cutoffs
#print axioms XuGap.JointInterior.distinct

end XuGap
