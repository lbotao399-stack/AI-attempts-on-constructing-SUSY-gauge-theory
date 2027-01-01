import TargetBareTransport.Labels
import TargetReconstruction.Bare.Turned
import TargetReconstruction.Bare.Angle
import TargetReconstruction.Bare.Adjoint

/-! Right angles and the antilinear adjoint on the actual bare polynomials. No identification of the two abstract groups is needed. -/

namespace TargetBareTransport
open TargetReconstruction Paper
open Filter
open scoped Topology
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}

theorem rotation (h : IsBare X mix ι) (k : IsBare Y mix κ)
    (A B : SL2) (a : RightAngle A B) (r : X.R) :
    relabel h k (X.turn (A,B) • r) = Y.turn (A,B) • relabel h k r := by
  obtain ⟨u,v,rfl⟩ := h.labels r
  obtain ⟨M,t,_⟩ := angleMatrix A B a
  obtain ⟨T,law,_⟩ := bareTurnMap_of angleMatrix angleEntries angleGroup
  have d : BareTurned A B v (T A B v) := (law A B a v _).mpr rfl
  rw [on_sum, smul_add, smul_add, h.turn_target A B M a t, h.turn A B a _ _ d,
    k.turn_target A B M a t, k.turn A B a _ _ d, on_sum]

theorem reflected (h : IsBare X mix ι) (k : IsBare Y mix κ) (r : X.R) :
    relabel h k (X.θ • r) = Y.θ • relabel h k r := by
  obtain ⟨u,v,rfl⟩ := h.labels r
  obtain ⟨T,law,_⟩ := bareAdjointMap_of angleMatrix angleEntries angleGroup
  have d : BareReflected v (T v) := (law v _).mpr rfl
  rw [on_sum, smul_add, smul_add, h.adjoint_target, h.adjoint _ _ d,
    k.adjoint_target, k.adjoint _ _ d, on_sum]

theorem action (h : IsBare X mix ι) (k : IsBare Y mix κ) (g : X.E) :
    ∃ g' : Y.E, ∀ r, relabel h k (g • r) = g' • relabel h k r := by
  obtain ⟨A,B,a,rfl|rfl⟩ := h.group g
  · exact ⟨Y.turn (A,B),rotation h k A B a⟩
  · refine ⟨Y.θ * Y.turn (A,B),fun r => ?_⟩
    rw [mul_smul, reflected, rotation h k A B a, mul_smul]

end
end TargetBareTransport

#print axioms TargetBareTransport.rotation
#print axioms TargetBareTransport.reflected
#print axioms TargetBareTransport.action
