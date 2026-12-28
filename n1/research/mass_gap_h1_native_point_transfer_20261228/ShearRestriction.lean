import D4Bridge.SpinPolynomials
import D4Bridge.LineCharacter

/-! Recover every diagonal point reading from polynomial dependence on the complex upper shear. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    (par : testParity C) (det : slotDetection C) (cover : pointLabels C)

theorem polynomial_entries (B : SpinKinematics Z.action) (i j : Fin 2) :
    regularPair (spinAlgebra B) (fun g => B.matrix g (spinUnit i) j) := by
  have u : conj (spinUnit i) = spinUnit i := by
    ext j
    simp [spinUnit,Pi.single_apply]
  constructor
  · exact ⟨Unit,inferInstance,fun _ => [(false,i,j)],fun _ => 1,fun g => by
      simp [spinMonomial,spinEntry]⟩
  · exact ⟨Unit,inferInstance,fun _ => [(true,i,j)],fun _ => 1,fun g => by
      simp [spinMonomial,spinEntry,dottedMap,u]⟩

include par det cover in
theorem diagonal_of_shear (h : shearPolynomial B (pointAction par det cover)) :
    diagonalOrbits C B := by
  intro v a
  obtain ⟨I,i,w,c,hc⟩ := glue_spin (polynomial_entries B) h v (C.formAt a a)
  let E := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,w ∘ E,c ∘ E,fun g => ?_⟩
  have b := image_action par det cover g v (Z.action.transform g⁻¹ a) (Z.action.transform g⁻¹ a)
  rw [Z.action.transform_inv] at b
  rw [b]
  exact (hc g).trans (E.sum_comp (fun k => spinMonomial (B.matrix g) (w k) * c k)).symm

#print axioms XuGap.NativeSchwartz.polynomial_entries
#print axioms XuGap.NativeSchwartz.diagonal_of_shear
end XuGap.NativeSchwartz
