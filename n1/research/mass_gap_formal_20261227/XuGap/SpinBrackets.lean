import XuGap.RayExt

/-!
# Polarizing translations using the mixed supercharge relation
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

variable {C} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}

theorem PointMultiplet.mixed_both (F : PointMultiplet Z.fields.susy V τ)
    (u d : WeylPair) (s : V) :
    F.rightHook.q d (F.leftHook.q u s) + F.leftHook.q u (F.rightHook.q d s) =
      (2:ℂ) • F.rightHook.direction s u d := by
  rw [F.rightHook.polar_direction]
  change F.rightHook.q d (spinEval u F.rightHook.Q s) +
    spinEval u F.rightHook.Q (F.rightHook.q d s) = _
  simp only [spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  linear_combination (norm := module) u 0 • F.rightHook.polar_bracket d 0 s
    + u 1 • F.rightHook.polar_bracket d 1 s

theorem MultipletChart.HasParity.translation (h : C.HasParity p s) (u d : WeylPair) :
    C.HasParity p (F.rightHook.direction s u d) := by
  have e := (((h.polarQ u).polarBar d).add ((h.polarBar d).polarQ u)).scale (1/2:ℂ)
  rw [F.mixed_both,smul_smul,Bool.not_not,show (1/2:ℂ)*2 = 1 by norm_num,one_smul] at e
  exact e

theorem HookFrame.q_scale (R : HookFrame V) (c : ℂ) (u : WeylPair) :
    R.q (c • u) = c • R.q u := (spinColumn R.bar).map_smul c u

theorem HookFrame.q_unit (R : HookFrame V) (i : Fin 2) :
    R.q (spinUnit i) = R.bar i := spinColumn_unit _ _

theorem HookFrame.j_unit (R : HookFrame V) (i k : Fin 2) :
    R.j i (spinUnit k) = R.J i k := spinColumn_unit _ _

theorem PointMultiplet.axial_eval (F : PointMultiplet Z.fields.susy V τ) (u d : WeylPair) :
    F.axialState (u,d) = spinEval u (fun i => F.rightHook.j i d) := by
  simp [PointMultiplet.axialState,PointMultiplet.axialForm,HookFrame.j,spinColumn,
    PointMultiplet.rightHook,spinEval]

#print axioms XuGap.PointMultiplet.mixed_both
#print axioms XuGap.MultipletChart.HasParity.translation
#print axioms XuGap.HookFrame.q_scale
#print axioms XuGap.HookFrame.q_unit
#print axioms XuGap.HookFrame.j_unit
#print axioms XuGap.PointMultiplet.axial_eval

end XuGap
