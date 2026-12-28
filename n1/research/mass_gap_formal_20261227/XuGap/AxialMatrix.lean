import XuGap.AxialWeight

/-!
# All four current components from a single polarized family
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

def PointMultiplet.axialMatrix (F : PointMultiplet Z.fields.susy V τ) :
    SpinSlots 2 2 →ₗ[ℂ] V where
  toFun X := ∑ i : Fin 2, ∑ k : Fin 2, X (i,k) • F.J i k
  map_add' X Y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Pi.smul_apply,smul_eq_mul,← smul_smul,Finset.smul_sum,RingHom.id_apply]

theorem PointMultiplet.matrix_slot (F : PointMultiplet Z.fields.susy V τ) (i k : Fin 2) :
    F.axialMatrix (Pi.single (i,k) 1) = F.J i k := by
  fin_cases i <;> fin_cases k <;>
    simp [axialMatrix,Fin.sum_univ_two,Pi.single_apply]

theorem PointMultiplet.matrix_extremal (F : PointMultiplet Z.fields.susy V τ) (z : ℂ) :
    F.axialMatrix (extremal 2 2 z) = F.axialState (spinLine z,conj (spinLine z)) := by
  simp [axialMatrix,Fin.sum_univ_two,extremal,axialState,axialForm,spinColumn,spinEval,spinLine]
  module

variable (j : ∀ i k, C.HasParity false (F.J i k))

include j in
theorem MultipletChart.matrix_parity (X : SpinSlots 2 2) : C.HasParity false (F.axialMatrix X) := by
  simp only [PointMultiplet.axialMatrix,LinearMap.coe_mk,AddHom.coe_mk,Fin.sum_univ_two]
  exact (((j 0 0).scale _).add ((j 0 1).scale _)).add
    (((j 1 0).scale _).add ((j 1 1).scale _))

include j in
theorem MultipletChart.axial_parity (u : WeylPair) :
    C.HasParity false (F.axialState (u,conj u)) := by
  simp only [PointMultiplet.axialState,PointMultiplet.axialForm,spinColumn,
    spinEval,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.id_apply]
  exact ((((j 0 0).scale _).add ((j 0 1).scale _)).scale _).add
    ((((j 1 0).scale _).add ((j 1 1).scale _)).scale _)

variable (a : C.axialFrames)

include j a in
theorem MultipletChart.vector_law : EvenSpinLaw C 1 F.axialMatrix := by
  refine ⟨MultipletChart.matrix_parity j,fun z => ?_⟩
  have h : spinLine z ≠ 0 := fun e => by
    have k := congrFun e 0
    simp [spinLine] at k
  obtain ⟨c,hc,hu⟩ := unit_spinor h
  obtain ⟨y,T,d⟩ := a _ hu
  let r := (c:ℂ) * conj (c:ℂ)
  have hr : r ≠ 0 := by simp [r,hc.ne']
  refine ⟨_,y,T,r⁻¹ • F.axialState (y,conj y),?_,
    (MultipletChart.axial_parity j _).scale _,?_⟩
  · rw [spinRay_scale,spinRay_line] at hu ⊢
    rw [PiLp.smul_apply,smul_eq_mul] at hu
    rw [eq_inv_of_mul_eq_one_left hu]
    rfl
  rw [F.matrix_extremal]
  rw [F.axial_scale] at d
  simpa only [r,inv_smul_smul₀ hr] using d.scale r⁻¹

include j a in
theorem MultipletChart.axial_low (P : CapLift Z.action) (i k : Fin 2) :
    LowComponent C false (F.J i k) 2 := by
  have h := (MultipletChart.vector_law j a).low (by norm_num) P (Pi.single (i,k) 1)
  rw [F.matrix_slot,show (1:ℝ)+1=2 by norm_num] at h
  exact h

#print axioms XuGap.PointMultiplet.matrix_slot
#print axioms XuGap.PointMultiplet.matrix_extremal
#print axioms XuGap.MultipletChart.matrix_parity
#print axioms XuGap.MultipletChart.axial_parity
#print axioms XuGap.MultipletChart.vector_law
#print axioms XuGap.MultipletChart.axial_low

end XuGap
