import XuGap.PhysicalDescent
import XuGap.AxialTransform

/-!
# The four components of the physical axial vector
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}


variable {C} {p : Bool} {s f : V} {j : ℝ} {u v : WeylPair}
  {T : SpinFrame Z u v} {m n : ℕ}

def PointMultiplet.axialTable (F : PointMultiplet Z.fields.susy V τ) :
    SpinSlots 2 2 →ₗ[ℂ] V :=
  ∑ i : SpinSlot, (LinearMap.proj i).smulRight (F.J i.1 i.2)

theorem PointMultiplet.axialTable_basis (F : PointMultiplet Z.fields.susy V τ)
    (i k : Fin 2) :
    F.axialTable ((Pi.basisFun ℂ SpinSlot) (i,k)) = F.J i k := by
  simp [PointMultiplet.axialTable,LinearMap.sum_apply,Pi.basisFun_apply,
    Pi.single_apply,ite_smul]

theorem PointMultiplet.axialTable_ray (F : PointMultiplet Z.fields.susy V τ) (z : ℂ) :
    F.axialTable (extremal 2 2 z) = F.axialState (spinLine z,conj (spinLine z)) := by
  simp [PointMultiplet.axialTable,LinearMap.sum_apply,Fintype.sum_prod_type,
    Fin.sum_univ_two,extremal,PointMultiplet.axialState,PointMultiplet.axialForm,
    spinColumn,spinEval,spinLine,smul_add,smul_smul]

theorem MultipletChart.axialState_parity (h : ∀ i j, C.HasParity false (F.J i j))
    (v : WeylPair × WeylPair) : C.HasParity false (F.axialState v) := by
  simp only [PointMultiplet.axialState,PointMultiplet.axialForm,spinColumn,
    LinearMap.coe_mk,AddHom.coe_mk,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.id_apply]
  exact (((h 0 0).scale _).add ((h 0 1).scale _)).scale _ |>.add
    ((((h 1 0).scale _).add ((h 1 1).scale _)).scale _)

theorem MultipletChart.axial_slots (p : ∀ i j, C.HasParity false (F.J i j))
    (a : C.EvenOrbit 1 F.axialTable) : C.axialVector := by
  intro i j
  rw [← F.axialTable_basis i j]
  apply a.mem
  rw [F.axialTable_basis]
  exact p i j

#print axioms XuGap.PointMultiplet.axialTable_basis
#print axioms XuGap.PointMultiplet.axialTable_ray
#print axioms XuGap.MultipletChart.axialState_parity
#print axioms XuGap.MultipletChart.axial_slots

end XuGap
