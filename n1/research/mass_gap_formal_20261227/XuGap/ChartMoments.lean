import XuGap.ChartActions

/-!
# The mixed bracket fixes the derivative of each compressed field

Both parities use the same energy cutoff. The four physical moments
of the translation measure enter through the original mixed algebra.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}


def pauliEntry {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (P : Fin 4 → Y) (i j : Fin 2) : Y :=
  if i = j then
    if i = 0 then P 0 + P 3 else P 0 - P 3
  else
    if i = 0 then P 1 - Complex.I • P 2 else P 1 + Complex.I • P 2

def JointSpectrum.pauli (S : JointSpectrum H) (e : ℝ) :=
  pauliEntry (fun j => S.axisMoment j e)

variable {e : ℝ}

theorem ContinuumSector.pauli_action (X : ContinuumSector J Λ ι) (he : 0 ≤ e)
    (i j : Fin 2) (x : H) :
    (bispinor X.fields.susy.P i j (X.energy.core he x) : H) = J.pauli e i j x := by
  unfold bispinor JointSpectrum.pauli pauliEntry
  split_ifs <;>
    simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      Submodule.coe_add,Submodule.coe_sub,Submodule.coe_smul,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      X.moment_vector _ he]

theorem ContinuumSector.pauli_bracket (X : ContinuumSector J Λ ι) (he : 0 ≤ e)
    (i j : Fin 2) :
    X.fields.susy.bandQ X.energy i e * X.fields.susy.bandBar X.energy j e +
    X.fields.susy.bandBar X.energy j e * X.fields.susy.bandQ X.energy i e =
      (2:ℂ) • J.pauli e i j := by
  apply ContinuousLinearMap.ext
  intro x
  rw [Superalgebra.bandQ,Superalgebra.bandBar,dif_pos he,dif_pos he,
    X.fields.susy.cut_mixed,X.pauli_action he,ContinuousLinearMap.smul_apply]

omit [CompleteSpace H] in
theorem bandAct_both {Q B P : H →L[ℂ] H} (h : Q*B+B*Q = (2:ℂ) • P)
    (A : H →L[ℂ] H) (p : Bool) :
    bandAct Q (!p) (bandAct B p A) + bandAct B (!p) (bandAct Q p A) =
      (2:ℂ) • translationAction P A := by
  change rotatedAction Q (!p) (rotatedAction B p A) +
    rotatedAction B (!p) (rotatedAction Q p A) = _
  rw [rotatedAction_pair,h,translationAction,translationAction,LinearMap.smul_apply,
    LinearMap.smul_apply,gradedAction_scalar,smul_comm]

variable (C : MultipletChart Z F)

theorem MultipletChart.part_deriv (he : 0 ≤ e) (i j : Fin 2) (p : Bool) (v : V) :
    C.part p e (F.deriv i j v) = translationAction (J.pauli e i j) (C.part p e v) := by
  let b := C.actions he
  change b.part p (F.deriv i j v) = translationAction _ (b.part p v)
  apply smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0)
  have h := b.Q i (F.bar j v) (!p)
  have g := b.bar j (F.Q i v) (!p)
  rw [Bool.not_not] at h g
  dsimp only
  rw [← map_smul,← F.mixed,map_add,add_comm,h,g,b.bar,b.Q,
    bandAct_both (Z.pauli_bracket he i j)]

theorem MultipletChart.full_deriv (he : 0 ≤ e) (i j : Fin 2) (v : V) :
    C.full (F.deriv i j v) e = translationAction (J.pauli e i j) (C.full v e) := by
  rw [C.split,C.split v,map_add,C.part_deriv he,C.part_deriv he]

#print axioms XuGap.ContinuumSector.pauli_action
#print axioms XuGap.ContinuumSector.pauli_bracket
#print axioms XuGap.bandAct_both
#print axioms XuGap.MultipletChart.part_deriv
#print axioms XuGap.MultipletChart.full_deriv

end XuGap
