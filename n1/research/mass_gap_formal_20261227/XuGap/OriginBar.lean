import XuGap.ScalarPower

/-!
# The dotted variation at a point on the common smooth domain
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

variable {s f : V} {u v : WeylPair} {T : SpinFrame Z u v} {j : ℝ}

theorem MultipletChart.odd_entry (C : MultipletChart Z F)
    (h : SingleParity F true s) (i l : J.resolution.smooth) :
    C.point s i l = (Z.fields.form (C.label true s)).read 0 i l := by
  refine add_eq_right.mpr ?_
  apply (C.part_value i l false s).eq OriginValue.empty
  intro g _
  have t : ∀ f, F.smear f false s = 0 := h
  simp only [readTest,LinearMap.add_apply,LinearMap.smul_apply,t,smul_zero,add_zero,
    LinearMap.zero_apply,inner_zero_right]

theorem MultipletChart.test_polar_bar (C : MultipletChart Z F) (s : V) (u : WeylPair)
    (g : SpaceTest) :
    C.readTest true g (F.rightHook.q (conj u) s) =
      rotatedAction (Z.coreBar u) false (C.readTest false g s) := by
  have e (i : Fin 2) : C.readTest true g (F.bar i s) =
      Z.fields.susy.dotted i false (C.readTest false g s) :=
    C.readBar g i s false
  simp only [HookFrame.q,PointMultiplet.rightHook,ContinuumSector.coreBar,spinEval,
    LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,e,Superalgebra.dotted,
    rotatedAction,gradedAction_even,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  module

theorem MultipletChart.point_polar_bar (h : C.HasParity false s) (u : WeylPair)
    (i l : J.resolution.smooth) :
    C.point (F.rightHook.q (conj u) s) i l = descentPhase *
      (C.point s (Z.coreQ u i) l - C.point s i (Z.coreBar u l)) := by
  rw [C.odd_entry (h.polarBar _).1,C.even_entry h.1,C.even_entry h.1]
  apply (C.part_value i l true _).eq (((C.part_value (Z.coreQ u i) l false s).minus
    (C.part_value i (Z.coreBar u l) false s)).times descentPhase)
  intro g _
  rw [C.test_polar_bar,rotatedAction,LinearMap.smul_apply,gradedAction_even,
    LinearMap.smul_apply,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    inner_smul_right,inner_sub_right,Z.core_pair]

theorem SpinFrame.component.polar_bar (a : T.component C j s f)
    (h : C.HasParity false s) (b : C.HasParity false f) :
    T.component C (j+1/2) (F.rightHook.q (conj u) s) (F.rightHook.q (conj v) f) := by
  have left (c : ℂ) (i l : J.resolution.smooth) :
      C.point f (c • i) l = conj c * C.point f i l := by
    simp only [MultipletChart.point,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,mul_add]
  have right (c : ℂ) (i l : J.resolution.smooth) :
      C.point f i (c • l) = c * C.point f i l := by
    simp only [MultipletChart.point,map_smul,smul_eq_mul,mul_add]
  intro E i l
  rw [MultipletChart.point_polar_bar b,MultipletChart.point_polar_bar h,
    T.spin E,(T.spin E).bar,left,right,boostFactor_conj,a E,a E,boostFactor_add]
  ring

#print axioms XuGap.MultipletChart.odd_entry
#print axioms XuGap.MultipletChart.test_polar_bar
#print axioms XuGap.MultipletChart.point_polar_bar
#print axioms XuGap.SpinFrame.component.polar_bar

end XuGap
