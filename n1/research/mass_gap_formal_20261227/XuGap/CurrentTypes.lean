import XuGap.EvenTypes

/-!
# The two one-form components are descendants of the vector

The velocity contraction has smaller weight under the chosen boost.
Its global energy power still follows from the full vector orbit.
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

omit [CompleteSpace H] in
theorem spin_mem (W : Submodule ℂ V) {a : Fin 2 → V}
    (h : ∀ i, a i ∈ W) (u : WeylPair) : spinColumn a u ∈ W :=
  W.add_mem (W.smul_mem _ (h 0)) (W.smul_mem _ (h 1))

omit [CompleteSpace H] in
theorem pauli_mem (W : Submodule ℂ V) {a : SpinSlot → V}
    (h : ∀ i, a i ∈ W) (i : Fin 4) : pauliRead i a ∈ W := by
  unfold pauliRead
  split_ifs <;> apply W.smul_mem <;>
    first | exact W.add_mem (h _) (h _) | exact W.sub_mem (h _) (h _)

def MultipletChart.axialVector (C : MultipletChart Z F) : Prop :=
  ∀ i k, F.J i k ∈ C.vectorSpace

theorem MultipletChart.descendant (a : s ∈ C.vectorSpace) (i : Fin 2) :
    F.bar i s ∈ C.descendants := Submodule.subset_span ⟨_,a,i,rfl⟩

theorem MultipletChart.axialVector.current (a : C.axialVector) (u : WeylPair) :
    F.rayCurrent u ∈ C.descendants := by
  unfold PointMultiplet.rayCurrent onRay HookFrame.currentForm
  apply C.descendants.smul_mem
  change spinColumn (fun i => spinColumn (fun j => spinColumn
    (fun k => F.bar j (F.J i k)))) u (conj u) (conj u) ∈ _
  simp only [spinColumn,LinearMap.coe_mk,AddHom.coe_mk,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply]
  repeat' first | apply C.descendants.add_mem | apply C.descendants.smul_mem |
    exact MultipletChart.descendant (a _ _) _

theorem MultipletChart.axialVector.velocity (a : C.axialVector) (w : Momentum) (u : WeylPair) :
    F.oneForm w u ∈ C.descendants := by
  apply spin_mem
  intro i
  apply C.descendants.smul_mem
  apply MultipletChart.descendant
  apply C.vectorSpace.sum_mem
  intro k _
  apply C.vectorSpace.smul_mem
  exact pauli_mem C.vectorSpace (fun j => a j.1 j.2) k

#print axioms XuGap.spin_mem
#print axioms XuGap.pauli_mem
#print axioms XuGap.MultipletChart.descendant
#print axioms XuGap.MultipletChart.axialVector.current
#print axioms XuGap.MultipletChart.axialVector.velocity

end XuGap
