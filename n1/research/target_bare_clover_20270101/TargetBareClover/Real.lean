import TargetBareClover.Average

/-! Reflection-symmetric average. Antilinearity is used twice and the scalar weight is real. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open BareArray
variable {C : Angles} (D : Maps C)
def halfSum (f : Bare →ₗ[ℂ] Bare) : Bare →ₗ[ℂ] Bare where
  toFun v := (2:ℂ)⁻¹ • (f v + D.j (f (D.j v)))
  map_add' := by
    intro x y
    simp only [map_add]
    rw [add_add_add_comm,smul_add]
  map_smul' := by
    intro z v
    simp only [map_smul,map_smulₛₗ,starRingEnd_apply,star_star,RingHom.id_apply]
    rw [← smul_add,smul_comm]

theorem halfSum_real (f : Bare →ₗ[ℂ] Bare) (v : Bare) :
    halfSum D f (D.j v) = D.j (halfSum D f v) := by
  simp only [halfSum,LinearMap.coe_mk,AddHom.coe_mk,map_smulₛₗ,map_inv₀,
    map_ofNat,map_add,D.j_sq]
  rw [add_comm]

theorem halfSum_turn {f : Bare →ₗ[ℂ] Bare}
    (h : ∀ g v, f (D.t g v) = D.t g (f v)) (g : G C) (v : Bare) :
    halfSum D f (D.t g v) = D.t g (halfSum D f v) := by
  simp only [halfSum,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul,h,
    D.swap,exchange_exchange]

def project : Bare →ₗ[ℂ] Bare := halfSum D (averageTurn D)

theorem project_fixed (u : Field → ℂ) :
    project D (reference u) = reference u := by
  have e := ((D.reflected _ _).mp (reflected u)).symm
  change (2:ℂ)⁻¹ • (averageTurn D (reference u) + D.j
    (averageTurn D (D.j (reference u)))) = _
  rw [e,averageTurn_fixed,averageTurn_fixed,← e,D.j_sq,← two_smul ℂ,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem project_range (v : Bare) : project D v ∈ LinearMap.range reference :=
  Submodule.smul_mem _ (2:ℂ)⁻¹ (Submodule.add_mem _ (averageTurn_mem D v)
    (reflect_mem D (averageTurn_mem D (D.j v))))

theorem project_idem (v : Bare) : project D (project D v) = project D v := by
  obtain ⟨u,h⟩ := project_range D v
  rw [← h,project_fixed]

theorem project_turn (g : G C) (v : Bare) : project D (D.t g v) = D.t g (project D v) :=
  halfSum_turn D (averageTurn_commutes D) _ _

theorem project_reflect (v : Bare) : project D (D.j v) = D.j (project D v) :=
  halfSum_real _ _ _

end
end TargetBareClover

#print axioms TargetBareClover.halfSum
#print axioms TargetBareClover.halfSum_real
#print axioms TargetBareClover.halfSum_turn
#print axioms TargetBareClover.project
#print axioms TargetBareClover.project_fixed
#print axioms TargetBareClover.project_range
#print axioms TargetBareClover.project_idem
#print axioms TargetBareClover.project_turn
#print axioms TargetBareClover.project_reflect
