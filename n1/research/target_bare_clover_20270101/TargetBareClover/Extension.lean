import TargetBareClover.Real

/-! Extending fitted columns to the entire bare algebra by one common projection. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open TargetLabelMotion

abbrev ColumnsMap := (Field → ℂ) →ₗ[ℂ] Bare

def descends (f : ColumnsMap) : Prop := ∀ u, symmetric u → f u = 0

def extend (f : ColumnsMap) : Bare →ₗ[ℂ] Bare :=
  (Fintype.linearCombination ℂ (fun l : Index => f (unit l.val))).comp
    (decoder.comp (project maps))

theorem extend_on (f : ColumnsMap) (h : descends f) (u : Field → ℂ) :
    extend f (reference u) = f u := by
  have e : decoder (reference u) = reduce u := funext (recover u)
  rw [extend,LinearMap.comp_apply,LinearMap.comp_apply,project_fixed,e,
    Fintype.linearCombination_apply]
  have d := h _ (remainder u)
  rw [map_sub,sub_eq_zero] at d
  rw [d,expand,map_sum]
  simp only [map_smul]

theorem extend_project (f : ColumnsMap) (v : Bare) :
    extend f (project maps v) = extend f v := by
  simp only [extend,LinearMap.comp_apply,project_idem]

theorem extend_turn (f : ColumnsMap) (h : descends f) (e : Equivariant f)
    (g : BareArray.G angles) (v : Bare) :
    extend f (maps.t g v) = maps.t g (extend f v) := by
  obtain ⟨u,q⟩ := project_range maps v
  rw [← extend_project f (maps.t g v),project_turn,← extend_project f v,← q,
    rotate_image,extend_on f h,extend_on f h]
  exact (maps.turned g _ _).mp (e _ _ _ g.property (BareArray.turns g) u)

theorem commutes (f : ColumnsMap) (h : descends f) (e : Equivariant f)
    (A B : SL2) (ha : RightAngle A B) : CommutesAt A B (extend f) := by
  let g : BareArray.G angles := ⟨(A,B),ha⟩
  intro v w r
  rw [(maps.turned g v w).mp r]
  exact (maps.turned g _ _).mpr (extend_turn f h e g v)

theorem extend_real (f : ColumnsMap) (h : descends f)
    (r : ∀ u, BareReflected (f u) (f (labelAdjoint u))) {v w : Bare}
    (k : BareReflected v w) : BareReflected (extend f v) (extend f w) := by
  obtain ⟨u,q⟩ := project_range maps v
  rw [(maps.reflected _ _).mp k]
  apply (maps.reflected _ _).mpr
  rw [← extend_project f (maps.j v),project_reflect,← extend_project f v,← q,
    ← (maps.reflected _ _).mp (reflected u),extend_on f h,extend_on f h]
  exact (maps.reflected _ _).mp (r u)

end
end TargetBareClover

#print axioms TargetBareClover.ColumnsMap
#print axioms TargetBareClover.descends
#print axioms TargetBareClover.extend
#print axioms TargetBareClover.extend_on
#print axioms TargetBareClover.extend_project
#print axioms TargetBareClover.extend_turn
#print axioms TargetBareClover.commutes
#print axioms TargetBareClover.extend_real
