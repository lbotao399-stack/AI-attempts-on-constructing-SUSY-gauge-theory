import XuGap.DottedMotion

/-!
# Moving the polarized charge past translations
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

variable {l b : V} {z : WeylPair}
variable {d t y' : WeylPair} (a : ScalarSource C s l)

theorem HookFrame.p_unit (R : HookFrame V) (i k : Fin 2) (s : V) :
    R.p i (spinUnit k) s = R.d i k s := by
  have h : R.p i (spinUnit k) = R.d i k := spinColumn_unit _ _
  rw [h]

theorem PointMultiplet.bar_p (F : PointMultiplet Z.fields.susy V τ)
    (i : Fin 2) (z d : WeylPair) (v : V) :
    F.rightHook.q z (F.rightHook.p i d v) = F.rightHook.p i d (F.rightHook.q z v) := by
  have h (k j : Fin 2) : F.bar k (F.deriv i j v) = F.deriv i j (F.bar k v) :=
    F.leftHook.commute k j i v
  simp only [HookFrame.q,HookFrame.p,PointMultiplet.rightHook,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,h]
  module

theorem HookFrame.Q_p (R : HookFrame V) (i k : Fin 2) (d : WeylPair) (v : V) :
    R.Q i (R.p k d v) = R.p k d (R.Q i v) := by
  simp only [HookFrame.p,spinEval,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,R.commute]

include a in
theorem ScalarSource.first_velocity (h : dottedDet d z = 1) (w : Momentum) :
    F.rightHook.q z (F.oneForm w d) = F.vector w s := by
  rw [F.one_slot,map_sum,PointMultiplet.vector]
  simp only [map_smul,pauliRead_map,a.first_slot h,HookFrame.p_unit]
  rfl

def PointMultiplet.mixedB (F : PointMultiplet Z.fields.susy V τ)
    (d : WeylPair) (i k : Fin 2) :=
  (1/2:ℂ) • F.Q i (F.slotA d k d) - F.c₁ • F.rightHook.p k d (F.rightHook.j i d)

include a in
theorem ScalarSource.mixed_slot (h : dottedDet d z = 1) (i k : Fin 2) :
    F.rightHook.p i z (F.slotA d k d) - F.rightHook.p k d (F.slotA d i z) =
      F.rightHook.q z (F.mixedB d i k) := by
  have a₁ : F.rightHook.q z (F.Q i (F.slotA d k d)) + F.Q i (F.rightHook.p k d s) =
      (2:ℂ) • F.rightHook.p i z (F.slotA d k d) := by
    rw [← a.first_slot h]
    exact F.rightHook.polar_bracket z i _
  have a₂ : F.Q i (F.rightHook.p k d s) = F.rightHook.p k d (F.Q i s) :=
    F.rightHook.Q_p _ _ _ _
  rw [a.first_complement h,PointMultiplet.mixedB,map_add,map_smul,map_smul,
    map_sub,map_smul,map_smul,F.bar_p]
  linear_combination (norm := module) (-1/2:ℂ) • a₁ + (1/2:ℂ) • a₂

#print axioms XuGap.HookFrame.p_unit
#print axioms XuGap.PointMultiplet.bar_p
#print axioms XuGap.HookFrame.Q_p
#print axioms XuGap.ScalarSource.first_velocity
#print axioms XuGap.ScalarSource.mixed_slot

end XuGap
