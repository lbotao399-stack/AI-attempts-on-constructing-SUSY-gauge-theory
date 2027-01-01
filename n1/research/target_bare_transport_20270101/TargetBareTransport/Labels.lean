import TargetReconstruction.Statements.OneInputs

/-! Two presentations of a fitted array have exactly the same label relations. -/

namespace TargetBareTransport
open TargetReconstruction Paper
open Filter
open scoped Topology
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}

theorem covers (h : IsBare X mix ι) : Function.Surjective (X.b.coprod ι) := by
  intro r
  obtain ⟨u,v,e⟩ := h.labels r
  exact ⟨(u,v),e.symm⟩

theorem relations (h : IsBare X mix ι) (k : IsBare Y mix κ) :
    LinearMap.ker (X.b.coprod ι) = LinearMap.ker (Y.b.coprod κ) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.coprod_apply,
    h.direct, k.direct]

def relabel (h : IsBare X mix ι) (k : IsBare Y mix κ) : X.R ≃ₗ[ℂ] Y.R :=
  ((X.b.coprod ι).quotKerEquivOfSurjective (covers h)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (relations h k)).trans
      ((Y.b.coprod κ).quotKerEquivOfSurjective (covers k)))

theorem on_sum (h : IsBare X mix ι) (k : IsBare Y mix κ) (u v) :
    relabel h k (X.b u + ι v) = Y.b u + κ v := by
  let F := (X.b.coprod ι).quotKerEquivOfSurjective (covers h)
  let G := (Y.b.coprod κ).quotKerEquivOfSurjective (covers k)
  let e := Submodule.quotEquivOfEq _ _ (relations h k)
  change G (e (F.symm (F (Submodule.Quotient.mk (u,v))))) =
    G (Submodule.Quotient.mk (u,v))
  rw [LinearEquiv.symm_apply_apply, Submodule.quotEquivOfEq_mk]

theorem on_target (h : IsBare X mix ι) (k : IsBare Y mix κ) (u) :
    relabel h k (X.b u) = Y.b u := by
  simpa only [map_zero,add_zero] using on_sum h k u 0

theorem on_bare (h : IsBare X mix ι) (k : IsBare Y mix κ) (v) :
    relabel h k (ι v) = κ v := by
  simpa only [map_zero,zero_add] using on_sum h k 0 v

theorem unique (h : IsBare X mix ι) (k : IsBare Y mix κ) (f : X.R →ₗ[ℂ] Y.R)
    (a : ∀ u, f (X.b u) = Y.b u) (b : ∀ v, f (ι v) = κ v) :
    f = (relabel h k).toLinearMap := by
  apply LinearMap.ext
  intro r
  obtain ⟨u,v,rfl⟩ := h.labels r
  rw [map_add,a,b]
  exact (on_sum h k u v).symm

theorem inverse (h : IsBare X mix ι) (k : IsBare Y mix κ) (r : X.R) :
    relabel k h (relabel h k r) = r := by
  obtain ⟨u,v,rfl⟩ := h.labels r
  rw [on_sum, on_sum]

end
end TargetBareTransport

#print axioms TargetBareTransport.covers
#print axioms TargetBareTransport.relations
#print axioms TargetBareTransport.relabel
#print axioms TargetBareTransport.on_sum
#print axioms TargetBareTransport.on_target
#print axioms TargetBareTransport.on_bare
#print axioms TargetBareTransport.unique
#print axioms TargetBareTransport.inverse
