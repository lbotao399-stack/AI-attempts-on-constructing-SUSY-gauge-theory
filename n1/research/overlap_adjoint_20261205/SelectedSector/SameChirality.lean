import SelectedSector.Nilpotent

/-! Same-chirality anticommutators on the joint product domains. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [CompleteSpace H] {ι L : Type} [Group L] [TopologicalSpace L]
    (Z : ContinuumSector S L ι)

omit [CompleteSpace H] in
theorem spin_anti {D : Submodule ℂ H} (A : Fin 2 → Module.End ℂ D)
    (h : ∀ i j, A i * A j + A j * A i = 0) (u v : WeylPair) :
    spinEval u A * spinEval v A + spinEval v A * spinEval u A = 0 := by
  have ha : spinEval (u + v) A = spinEval u A + spinEval v A := by
    simp only [spinEval,Pi.add_apply,add_smul]
    abel
  have hh := homogeneous_zero A h (u + v)
  rw [ha,add_mul,mul_add,mul_add,homogeneous_zero A h,homogeneous_zero A h,
    zero_add,add_zero] at hh
  exact hh

theorem same_chirality (u v : WeylPair) (x z : H) :
    (graphPair x z ∈ closure {w : GraphSpace H |
      bracketGraph (chiral Z u) (chiral Z v) w.fst w.snd} ↔ z = 0) ∧
    (graphPair x z ∈ closure {w : GraphSpace H |
      bracketGraph (chiral Z u).reverse (chiral Z v).reverse w.fst w.snd} ↔ z = 0) :=
  ⟨(keeps_Q Z u).anti (keeps_Q Z v) (spin_anti _ Z.fields.susy.qq _ _) x z,
   (keeps_bar Z u).anti (keeps_bar Z v) (spin_anti _ Z.fields.susy.bb _ _) x z⟩

theorem mixed_core (u v : WeylPair) :
    Z.coreQ u * Z.coreBar v + Z.coreBar v * Z.coreQ u =
      (2:ℂ) • spinEval u (fun i => spinEval (conj v) (bispinor Z.fields.susy.P i)) := by
  apply XuGap.spin_bracket
  intro i
  rw [add_comm]
  apply XuGap.spin_bracket
  intro j
  rw [add_comm]
  exact Z.fields.susy.mixed i j

theorem real_core (u v : WeylPair) :
    (hermitian Z u).act * (hermitian Z v).act + (hermitian Z v).act * (hermitian Z u).act =
      (Z.coreQ u * Z.coreBar v + Z.coreBar v * Z.coreQ u) +
      (Z.coreQ v * Z.coreBar u + Z.coreBar u * Z.coreQ v) := by
  have ha : Z.coreQ u * Z.coreQ v + Z.coreQ v * Z.coreQ u = 0 :=
    spin_anti _ Z.fields.susy.qq _ _
  have hb : Z.coreBar u * Z.coreBar v + Z.coreBar v * Z.coreBar u = 0 :=
    spin_anti _ Z.fields.susy.bb _ _
  simp only [hermitian,add_mul,mul_add]
  rw [eq_neg_of_add_eq_zero_left ha,eq_neg_of_add_eq_zero_left hb]
  abel

#print axioms XuGap.SelectedSector.spin_anti
#print axioms XuGap.SelectedSector.same_chirality
#print axioms XuGap.SelectedSector.mixed_core
#print axioms XuGap.SelectedSector.real_core
end XuGap.SelectedSector
