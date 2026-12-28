import XuGap.ChartLeibniz
import XuGap.ChartMotion

/-!
# Variations of both parities at any spin polarization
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

variable {p q : Bool} {u v : V} {d : ℝ}

omit [CompleteSpace H] in
theorem bandAct_spin (A : Fin 2 → H →L[ℂ] H) (p : Bool) (X : H →L[ℂ] H) (z : WeylPair) :
    bandAct (spinEval z A) p X = spinEval z (fun i => bandAct (A i) p X) := by
  change rotatedAction (spinEval z A) p X = spinEval z (fun i => rotatedAction (A i) p X)
  cases p <;> simp only [spinEval,rotatedAction,LinearMap.smul_apply,
    gradedAction_odd,gradedAction_even,add_mul,mul_add,smul_mul_assoc,mul_smul_comm] <;> module

theorem MultipletChart.Q_action (h : SingleParity F p u) (i : Fin 2) (hd : 0 ≤ d) :
    C.full (F.Q i u) d = bandAct (Z.fields.susy.bandQ Z.energy i d) p (C.full u d) := by
  rw [C.single (h.Q i),C.single h]
  exact (C.actions hd).Q i u p

theorem MultipletChart.bar_action (h : SingleParity F p u) (i : Fin 2) (hd : 0 ≤ d) :
    C.full (F.bar i u) d = bandAct (Z.fields.susy.bandBar Z.energy i d) p (C.full u d) := by
  rw [C.single (h.bar i),C.single h]
  exact (C.actions hd).bar i u p

theorem MultipletChart.polar_bar (h : SingleParity F p u) (z : WeylPair) (hd : 0 ≤ d) :
    C.full (F.rightHook.q z u) d =
      bandAct (Z.spinBandBar d (conj z)) p (C.full u d) := by
  rw [ContinuumSector.spinBandBar,starRingEnd_self_apply,bandAct_spin]
  simp only [PointMultiplet.rightHook,HookFrame.q,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,Pi.add_apply,Pi.smul_apply,C.bar_action h _ hd]

theorem MultipletChart.polar_Q (h : SingleParity F p u) (z : WeylPair) (hd : 0 ≤ d) :
    C.full (F.leftHook.q z u) d =
      bandAct (Z.spinBandQ d z) p (C.full u d) := by
  rw [ContinuumSector.spinBandQ,bandAct_spin]
  simp only [PointMultiplet.leftHook,HookFrame.q,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,Pi.add_apply,Pi.smul_apply,C.Q_action h _ hd]

#print axioms XuGap.bandAct_spin
#print axioms XuGap.MultipletChart.Q_action
#print axioms XuGap.MultipletChart.bar_action
#print axioms XuGap.MultipletChart.polar_bar
#print axioms XuGap.MultipletChart.polar_Q

end XuGap
