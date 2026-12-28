import XuGap.CyclicRange

/-!
# The scalar L² component of an arbitrary Hilbert vector

Orthogonal projection is used before the inverse cyclic isometry.
This extension kills every already separated spectral component.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : JointSpectrum H) (y : H) [CompleteSpace H]

theorem JointSpectrum.cyclic_complete :
    CompleteSpace (J.cyclic y) := (J.cyclic_closed y).completeSpace_coe

def JointSpectrum.cyclicPart : H →L[ℂ] H :=
  letI := J.cyclic_complete y
  (J.cyclic y).subtypeL.comp (J.cyclic y).orthogonalProjection

theorem JointSpectrum.part_mem (x : H) :
    J.cyclicPart y x ∈ J.cyclic y := by
  letI := J.cyclic_complete y
  exact ((J.cyclic y).orthogonalProjection x).property

theorem JointSpectrum.part_self {x : H} (hx : x ∈ J.cyclic y) :
    J.cyclicPart y x = x := by
  letI := J.cyclic_complete y
  exact Submodule.orthogonalProjection_eq_self_iff.mpr hx

theorem JointSpectrum.part_perp (x : H) :
    x - J.cyclicPart y x ∈ (J.cyclic y)ᗮ := by
  letI := J.cyclic_complete y
  exact (J.cyclic y).sub_orthogonalProjection_mem_orthogonal x

theorem JointSpectrum.part_zero {x : H} (hx : x ∈ (J.cyclic y)ᗮ) :
    J.cyclicPart y x = 0 := by
  letI := J.cyclic_complete y
  exact congrArg Subtype.val (Submodule.orthogonalProjection_eq_zero_iff.mpr hx)

def JointSpectrum.scalarPart : H →L[ℂ] Lp ℂ 2 (J.vectorMeasure y) :=
  letI := J.cyclic_complete y
  (ContinuousLinearMap.snd ℂ _ _).comp
    ((J.cyclicGraph y).topologicalClosure.subtypeL.comp
      ((J.cyclicLeft y).equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (J.cyclic y).orthogonalProjection))

theorem JointSpectrum.scalar_pair (x : H) :
    (J.cyclicPart y x,J.scalarPart y x) ∈ (J.cyclicGraph y).topologicalClosure := by
  letI := J.cyclic_complete y
  let u := (J.cyclic y).orthogonalProjection x
  let z := (J.cyclicLeft y).equivRange.symm u
  have h : z.val.1 = J.cyclicPart y x :=
    congrArg Subtype.val ((J.cyclicLeft y).equivRange.apply_symm_apply u)
  change (J.cyclicPart y x,z.val.2) ∈ _
  rw [← h]
  exact z.property

theorem JointSpectrum.scalar_norm (x : H) :
    ‖J.cyclicPart y x‖ = ‖J.scalarPart y x‖ :=
  J.cyclic_closure_norm y (J.scalar_pair y x)

theorem JointSpectrum.scalar_read {f} (h : BoundedSymbol f) :
    (J.scalarPart y (J.read f y) : Momentum → ℂ) =ᵐ[J.vectorMeasure y] f ∘ splitPosition := by
  letI := J.vector_finite y
  obtain ⟨C,hC⟩ := h.2
  have hm : MemLp (f ∘ splitPosition) 2 (J.vectorMeasure y) :=
    MemLp.of_bound (h.1.comp splitPosition_continuous.measurable).aestronglyMeasurable C
      (Eventually.of_forall fun _ => hC _)
  have a : (J.read f y,hm.toLp _) ∈ (J.cyclicGraph y).topologicalClosure :=
    (J.cyclicGraph y).le_topologicalClosure ⟨f,h,rfl,hm.coeFn_toLp⟩
  have b := J.scalar_pair y (J.read f y)
  rw [J.part_self y (J.cyclic_read y h)] at b
  have t := J.cyclic_closure_norm y ((J.cyclicGraph y).topologicalClosure.sub_mem b a)
  simp only [Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero] at t
  rw [sub_eq_zero.mp (norm_eq_zero.mp t.symm)]
  exact hm.coeFn_toLp

#print axioms XuGap.JointSpectrum.cyclic_complete
#print axioms XuGap.JointSpectrum.part_mem
#print axioms XuGap.JointSpectrum.part_self
#print axioms XuGap.JointSpectrum.part_perp
#print axioms XuGap.JointSpectrum.part_zero
#print axioms XuGap.JointSpectrum.scalar_pair
#print axioms XuGap.JointSpectrum.scalar_norm
#print axioms XuGap.JointSpectrum.scalar_read

end XuGap
