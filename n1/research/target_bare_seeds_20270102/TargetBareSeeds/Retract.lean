import TargetBareSeeds.Star

/-! A linear replacement of the target labels, well-defined on the actual raw array. The kernel calculation is purely algebraic. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
open TargetBareTransport
open TargetBareDifferences (D code family family_path family_reference Seeds)
open TargetBareClover (mixtures reference)
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
  {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {F : Seeds}
variable {G : Seeds} (h : IsBare X G ι) {m : ℕ}
theorem kernel_le (h : IsBare X G ι) :
    LinearMap.ker (evaluate X ι) ≤ LinearMap.ker (replace reference) := by
  rintro ⟨u,v⟩ a
  change X.b u + ι v = 0 at a
  rw [LinearMap.mem_ker, replace, LinearMap.coprod_apply, LinearMap.id_apply]
  obtain ⟨d,rfl⟩ := (h.direct u v).mp a
  rw [TargetBareClover.cancel d,add_zero]

def erase (h : IsBare X G ι) : X.R →ₗ[ℂ] Bare :=
  ((LinearMap.ker (evaluate X ι)).liftQ (replace reference) (kernel_le h)).comp
    ((evaluate X ι).quotKerEquivOfSurjective (covers h)).symm.toLinearMap

theorem erase_eval (z : Input) :
    erase h (evaluate X ι z) = replace reference z := by
  let E := (evaluate X ι).quotKerEquivOfSurjective (covers h)
  change (LinearMap.ker (evaluate X ι)).liftQ (replace reference) (kernel_le h)
    (E.symm (E (Submodule.Quotient.mk z))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem erase_sum (u : Field → ℂ) (v : Bare) :
    erase h (X.b u + ι v) = reference u + v := by
  simpa only [evaluate, replace, LinearMap.coprod_apply, LinearMap.id_apply] using erase_eval h (u,v)

theorem erase_target (u : Field → ℂ) :
    erase h (X.b u) = reference u := by
  simpa only [map_zero,add_zero] using erase_sum h u 0

theorem erase_bare (v : Bare) : erase h (ι v) = v := by
  simpa only [map_zero,zero_add] using erase_sum h 0 v

theorem erase_kernel (r : X.R) :
    erase h r = 0 ↔ ∃ u, r = X.b u - ι (reference u) := by
  constructor
  · obtain ⟨u,v,rfl⟩ := h.labels r
    rw [erase_sum]
    intro e
    have a : v = -reference u := eq_neg_of_add_eq_zero_right e
    exact ⟨u, by rw [a,map_neg, sub_eq_add_neg]⟩
  · rintro ⟨u,rfl⟩
    rw [map_sub,erase_bare,erase_target,sub_self]

theorem erase_star (r : X.R) :
    erase h (X.θ • r) = TargetBareClover.maps.j (erase h r) := by
  obtain ⟨u,v,rfl⟩ := h.labels r
  have hv := (TargetBareClover.maps.reflected v _).mpr rfl
  rw [smul_add,h.adjoint_target,h.adjoint _ _ hv,erase_sum,erase_sum,map_add,
    (TargetBareClover.maps.reflected _ _).mp (TargetBareClover.reflected u)]

end
end TargetBareSeeds

#print axioms TargetBareSeeds.kernel_le
#print axioms TargetBareSeeds.erase
#print axioms TargetBareSeeds.erase_eval
#print axioms TargetBareSeeds.erase_sum
#print axioms TargetBareSeeds.erase_target
#print axioms TargetBareSeeds.erase_bare
#print axioms TargetBareSeeds.erase_kernel
#print axioms TargetBareSeeds.erase_star
