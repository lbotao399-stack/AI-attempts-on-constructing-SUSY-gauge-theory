import TargetBareClover.Extension

/-! Every allowed extension, including the action on non-target spectators. The complementary part need not vanish. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

def allowed (m : Bare →ₗ[ℂ] Bare) : Prop :=
  ∀ A B, RightAngle A B → CommutesAt A B m

theorem restriction {m : Bare →ₗ[ℂ] Bare} (h : allowed m) :
    descends (m.comp reference) ∧ Equivariant (m.comp reference) := by
  constructor
  · intro u d
    rw [LinearMap.comp_apply,cancel d,map_zero]
  · intro A B M a b u
    exact h A B a _ _ (equivariant A B M a b u)

theorem criterion (f : ColumnsMap) :
    (∃ m : Bare →ₗ[ℂ] Bare, allowed m ∧ m.comp reference = f) ↔
      descends f ∧ Equivariant f := by
  constructor
  · rintro ⟨m,h,rfl⟩
    exact restriction h
  · rintro ⟨d,e⟩
    exact ⟨extend f,commutes f d e,LinearMap.ext (extend_on f d)⟩

def complete (m : Bare →ₗ[ℂ] Bare) (f : ColumnsMap) : Bare →ₗ[ℂ] Bare :=
  extend f + m.comp (LinearMap.id - project maps)

theorem on_columns (m : Bare →ₗ[ℂ] Bare) {f : ColumnsMap} (h : descends f)
    (u : Field → ℂ) : complete m f (reference u) = f u := by
  simp only [complete,LinearMap.add_apply,extend_on f h,LinearMap.comp_apply,
    LinearMap.sub_apply,LinearMap.id_apply,project_fixed,sub_self,map_zero,add_zero]

theorem away (m : Bare →ₗ[ℂ] Bare) (f : ColumnsMap)
    {v : Bare} (hv : project maps v = 0) : complete m f v = m v := by
  have d : extend f v = 0 := by rw [← extend_project,hv,map_zero]
  simp only [complete,LinearMap.add_apply,d,zero_add,LinearMap.comp_apply,
    LinearMap.sub_apply,LinearMap.id_apply,hv,sub_zero]

theorem same (m : Bare →ₗ[ℂ] Bare) :
    complete m (m.comp reference) = m := by
  have d : descends (m.comp reference) := fun u h => by
    rw [LinearMap.comp_apply,cancel h,map_zero]
  ext v
  obtain ⟨u,k⟩ := project_range maps v
  rw [complete,LinearMap.add_apply,← extend_project _ v,← k,extend_on _ d,
    LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
    map_sub,k,add_sub_cancel]

theorem complete_allowed {m : Bare →ₗ[ℂ] Bare} (g : allowed m)
    {f : ColumnsMap} (h : descends f) (e : Equivariant f) :
    allowed (complete m f) := by
  intro A B ha v w q
  let s : BareArray.G angles := ⟨(A,B),ha⟩
  apply (maps.turned s _ _).mpr
  have r (x : Bare) : m (maps.t s x) = maps.t s (m x) :=
    (maps.turned s _ _).mp (g A B ha x _ ((maps.turned s _ _).mpr rfl))
  rw [(maps.turned s _ _).mp q]
  simp only [complete,LinearMap.add_apply,extend_turn f h e,LinearMap.comp_apply,
    LinearMap.sub_apply,LinearMap.id_apply,project_turn,map_add,map_sub,r]

end
end TargetBareClover

#print axioms TargetBareClover.allowed
#print axioms TargetBareClover.restriction
#print axioms TargetBareClover.criterion
#print axioms TargetBareClover.complete
#print axioms TargetBareClover.on_columns
#print axioms TargetBareClover.away
#print axioms TargetBareClover.same
#print axioms TargetBareClover.complete_allowed
