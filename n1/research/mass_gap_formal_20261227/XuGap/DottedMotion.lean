import XuGap.DottedSlot

/-!
# The directional one-form and the complementary descent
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

theorem PointMultiplet.slot_ray (F : PointMultiplet Z.fields.susy V τ) (u : WeylPair) :
    F.rayCurrent u = spinEval u (fun i => F.slotA (conj u) i (conj u)) := by
  have h (i : Fin 2) := F.rightHook.currentForm_diag i (conj u)
  have e : u = spinEval u spinUnit := by
    ext i
    fin_cases i <;> simp [spinEval,spinUnit,Pi.single_apply]
  rw [PointMultiplet.rayCurrent,onRay,
    show F.rightHook.currentForm u = F.rightHook.currentForm (spinEval u spinUnit) from
      congrArg _ e]
  simp only [spinEval,PointMultiplet.slotA,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,h,PointMultiplet.c₁]
  module

include a in
theorem ScalarSource.first_ray (h : dottedDet (conj u) z = 1) :
    F.rightHook.q z (F.rayCurrent u) = F.rightHook.direction s u (conj u) := by
  rw [F.slot_ray,F.rightHook.polar_direction]
  simp only [spinEval,map_add,map_smul,a.first_slot h]

include a in
theorem ScalarSource.first_complement (h : dottedDet d z = 1) (i : Fin 2) :
    F.slotA d i z = (1/2:ℂ) • F.Q i s + F.c₁ • F.rightHook.q z (F.rightHook.j i d) := by
  have e : F.rightHook.q d (F.rightHook.j i z) - F.rightHook.q z (F.rightHook.j i d) =
      dottedDet d z • (F.bar 0 (F.J i 1) - F.bar 1 (F.J i 0)) := by
    simp only [HookFrame.q,HookFrame.j,PointMultiplet.rightHook,spinEval,
      LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,dottedDet]
    module
  rw [PointMultiplet.slotA,← sub_eq_iff_eq_add,← smul_sub,e,h,one_smul,a.left_component]

theorem PointMultiplet.one_slot (F : PointMultiplet Z.fields.susy V τ)
    (w : Momentum) (d : WeylPair) :
    F.oneForm w d = ∑ j, (w j:ℂ) • pauliRead j
      (fun x => F.slotA d x.1 (spinUnit x.2)) := by
  have k (i j : Fin 2) : F.rightHook.j i (spinUnit j) = F.J i j :=
    spinColumn_unit _ _
  let L : V →ₗ[ℂ] V := F.c₁ • F.rightHook.q d
  have a : F.oneForm w d = L (∑ j, (w j:ℂ) • pauliRead j (fun x => F.J x.1 x.2)) := by
    simp only [L,PointMultiplet.c₁,PointMultiplet.oneForm,HookFrame.q,spinColumn,spinEval,
      LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,LinearMap.add_apply,
      PointMultiplet.rightHook]
    module
  rw [a,map_sum]
  simp only [map_smul,pauliRead_map,PointMultiplet.slotA,k]
  rfl

#print axioms XuGap.PointMultiplet.slot_ray
#print axioms XuGap.ScalarSource.first_ray
#print axioms XuGap.ScalarSource.first_complement
#print axioms XuGap.PointMultiplet.one_slot

end XuGap
