import XuGap.ChartParity

/-!
# Physical parity changes under the same two charge actions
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

variable {C} {p : Bool} {v w : V}

theorem action_parity {R : Type} [Ring R] [Algebra ℂ R] {Q G Y : R}
    (hq : Q*G = -(G*Q)) (h : G*Y*G = if p then -Y else Y) :
    G * rotatedAction Q p Y * G =
      if !p then -rotatedAction Q p Y else rotatedAction Q p Y := by
  have ha : G*(Q*Y)*G = -(Q*(G*Y*G)) := by
    rw [← mul_assoc,← neg_eq_iff_eq_neg.mpr hq,neg_mul,neg_mul]
    simp only [mul_assoc]
  have hb : G*(Y*Q)*G = -(G*Y*G*Q) := by
    rw [mul_assoc _ (Y*Q),mul_assoc Y,hq,mul_neg,mul_neg]
    simp only [mul_assoc]
  cases p <;>
    simp only [rotatedAction,LinearMap.smul_apply,gradedAction_odd,gradedAction_even,
      mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_sub,sub_mul,
      ha,hb,h,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false,
      neg_mul,mul_neg,neg_neg,smul_add,smul_sub,smul_neg]
  abel

theorem MultipletChart.HasParity.Q (a : C.HasParity p v) (i : Fin 2) :
    C.HasParity (!p) (F.Q i v) := by
  refine ⟨a.1.Q i,fun f hf => ?_⟩
  rw [C.readQ]
  exact action_parity (Z.fields.oddQ i) (a.2 f hf)

theorem MultipletChart.HasParity.bar (a : C.HasParity p v) (i : Fin 2) :
    C.HasParity (!p) (F.bar i v) := by
  refine ⟨a.1.bar i,fun f hf => ?_⟩
  rw [C.readBar]
  exact action_parity (Z.fields.oddBar i) (a.2 f hf)

theorem MultipletChart.HasParity.polarQ (a : C.HasParity p v) (z : WeylPair) :
    C.HasParity (!p) (F.leftHook.q z v) :=
  ((a.Q 0).scale (z 0)).add ((a.Q 1).scale (z 1))

theorem MultipletChart.HasParity.polarBar (a : C.HasParity p v) (z : WeylPair) :
    C.HasParity (!p) (F.rightHook.q z v) :=
  ((a.bar 0).scale (z 0)).add ((a.bar 1).scale (z 1))

#print axioms XuGap.action_parity
#print axioms XuGap.MultipletChart.HasParity.Q
#print axioms XuGap.MultipletChart.HasParity.bar
#print axioms XuGap.MultipletChart.HasParity.polarQ
#print axioms XuGap.MultipletChart.HasParity.polarBar

end XuGap
