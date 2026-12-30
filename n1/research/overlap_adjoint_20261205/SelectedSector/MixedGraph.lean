import SelectedSector.SameChirality

/-! The graph closures of mixed anticommutators use the actual
four translation moments. The mixed chiral formula retains order
of the two Weyl arguments. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [CompleteSpace H] {ι L : Type} [Group L] [TopologicalSpace L]
    (Z : ContinuumSector S L ι)

theorem mixed_cut (u v : WeylPair) {e : ℝ} (he : 0 ≤ e) (x : H) :
    ((Z.coreQ u * Z.coreBar v + Z.coreBar v * Z.coreQ u) (Z.energy.core he x) : H) =
      (2:ℂ) • (spinEval u (fun i => spinEval (conj v) (S.pauli e i))) x := by
  rw [mixed_core]
  simp only [spinEval,LinearMap.smul_apply,LinearMap.add_apply,Submodule.coe_smul,
    Submodule.coe_add,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    Z.pauli_action he]

theorem mixed_graph (u v : WeylPair) (x z : H) :
    graphPair x z ∈ closure {w : GraphSpace H |
      bracketGraph (chiral Z u) (chiral Z v).reverse w.fst w.snd} ↔
    ∀ {e : ℝ}, 0 ≤ e →
      (2:ℂ) • (spinEval u (fun i => spinEval (conj v) (S.pauli e i))) x = S.cut e z := by
  rw [(keeps_Q Z u).bracketGraph_iff (keeps_bar Z v)]
  constructor
  · intro h e he
    rw [←mixed_cut Z u v he x]
    exact congrArg Subtype.val (h he)
  intro h e he
  exact Subtype.ext ((mixed_cut Z u v he x).trans (h he))

theorem real_graph (u v : WeylPair) (x z : H) :
    graphPair x z ∈ closure {w : GraphSpace H |
      bracketGraph (hermitian Z u) (hermitian Z v) w.fst w.snd} ↔
    ∀ {e : ℝ}, 0 ≤ e →
      (2:ℂ) • (spinEval u (fun i => spinEval (conj v) (S.pauli e i))) x +
      (2:ℂ) • (spinEval v (fun i => spinEval (conj u) (S.pauli e i))) x = S.cut e z := by
  rw [(keeps_real Z u).bracketGraph_iff (keeps_real Z v),real_core]
  constructor
  · intro h e he
    rw [←mixed_cut Z u v he x,←mixed_cut Z v u he x]
    exact congrArg Subtype.val (h he)
  intro h e he
  apply Subtype.ext
  rw [LinearMap.add_apply,Submodule.coe_add,mixed_cut Z u v he x,mixed_cut Z v u he x]
  exact h he

#print axioms XuGap.SelectedSector.mixed_cut
#print axioms XuGap.SelectedSector.mixed_graph
#print axioms XuGap.SelectedSector.real_graph
end XuGap.SelectedSector
