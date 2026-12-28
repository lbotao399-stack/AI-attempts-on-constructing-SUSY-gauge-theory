import XuGap.SpecialGap

/-!
# The actual dotted charge and the momentum of an oriented null ray

The identity label is killed by translations on both parities.
All actions are those of the same point multiplet on the same sector.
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


variable {C} {s a d b f w : V} {u v : WeylPair} {p : Bool} {r t c j : ℝ}
    {T : SpinFrame Z u v}

variable {l : V} {z : WeylPair}

def PointMultiplet.nullD (F : PointMultiplet Z.fields.susy V τ) (u : WeylPair) :
    Module.End ℂ V := ∑ i, u i • F.rightHook.p i (conj u)

theorem PointMultiplet.null_translation (F : PointMultiplet Z.fields.susy V τ)
    (u : WeylPair) (s : V) :
    F.nullD u s = F.rightHook.direction s u (conj u) := by
  simp only [PointMultiplet.nullD,Fin.sum_univ_two,HookFrame.p,HookFrame.direction,
    spinColumn,LinearMap.coe_mk,AddHom.coe_mk,spinEval,LinearMap.add_apply,LinearMap.smul_apply]

theorem PointMultiplet.null_bar (F : PointMultiplet Z.fields.susy V τ)
    (u z : WeylPair) (s : V) :
    F.rightHook.q z (F.nullD u s) = F.nullD u (F.rightHook.q z s) := by
  simp only [PointMultiplet.nullD,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_smul,F.bar_p]

theorem ScalarSource.deriv_unit (a : ScalarSource C s l) (i j : Fin 2) :
    F.deriv i j l = 0 := by
  apply F.detects
  intro f p
  rw [F.hd,map_zero]
  cases p with
  | false =>
    obtain ⟨v,hv⟩ := a.constant f
    rw [hv,map_smul]
    simp [Superalgebra.deriv,translationAction,gradedAction_even]
  | true =>
    have h : F.smear f true l = 0 := a.identity.1 f
    rw [h,map_zero]

theorem ScalarSource.null_unit (a : ScalarSource C s l) (u : WeylPair) :
    F.nullD u l = 0 := by
  simp [PointMultiplet.nullD,HookFrame.p,PointMultiplet.rightHook,spinEval,a.deriv_unit]

theorem MultipletChart.null_momentum (C : MultipletChart Z F) (hc : 0 < c) (s : V) :
    C.full (F.nullD u s) c = J.rayAct u c (C.full s c) := by
  rw [F.null_translation,C.ray_action hc.le,JointSpectrum.rayAct,bandAct_translation]

#print axioms XuGap.PointMultiplet.null_translation
#print axioms XuGap.PointMultiplet.null_bar
#print axioms XuGap.ScalarSource.deriv_unit
#print axioms XuGap.ScalarSource.null_unit
#print axioms XuGap.MultipletChart.null_momentum

end XuGap
