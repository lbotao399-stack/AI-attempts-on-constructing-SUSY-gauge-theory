import TargetBareTransport.Limits
import TargetBareTransport.Symmetry

/-! Only the observation map changes. The same continuum space, operations, low fields, stress and interaction witnesses serve both presentations. -/

namespace TargetBareTransport
open TargetReconstruction Paper
open Filter
open scoped Topology
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
variable {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {ref : (Field → ℂ) →ₗ[ℂ] Bare}
  {φ ψ : ℕ → ℕ} {S : ℕ → Word Y.R → ℂ} {W : Word Y.R → ℂ}

def limitData (h : IsBare X mix ι) (k : IsBare Y mix κ)
    (L : LimitData X (W ∘ words (relabel h k))) : LimitData Y W where
  V := L.V
  o := L.o
  o' := L.o'
  j := L.j
  d := L.d
  δ := L.δ
  z := L.z
  y := L.y
  w := L.w
  R := L.R
  n := L.n
  π := L.π.comp (relabel k h).toLinearMap
  onto := L.onto.comp (relabel k h).surjective
  kernel := by
    intro g r hr
    obtain ⟨g',e⟩ := action k h g
    change L.π (relabel k h (g • r)) = 0
    rw [e]
    exact L.kernel g' _ hr
  rot := by
    intro A B a r
    change L.π (relabel k h (Y.turn (A,B) • r)) = _
    rw [rotation k h A B a,L.rot A B a]
    rfl
  star := by
    intro r
    change L.π (relabel k h (Y.θ • r)) = _
    rw [reflected,L.star]
    rfl
  label := by
    intro u
    change L.π (relabel k h (Y.b u)) = _
    rw [on_target,L.label]
  faithful := by
    intro u hu
    apply (relabel k h).injective
    rw [on_target,L.faithful u hu,map_zero]
  W' := L.W'
  limit := by
    intro w sep
    have e := L.limit _ ((disjoined (relabel k h)).mpr sep)
    rw [Function.comp_apply,undo] at e
    unfold words at e
    rw [List.map_map] at e
    exact e
  M := L.M
  finite := L.finite
  approximated := L.approximated
  momentum := L.momentum
  algebra := L.algebra
  variation := L.variation
  laws := L.laws
  labels := L.labels
  flux := L.flux
  interaction := L.interaction

end
end TargetBareTransport

#print axioms TargetBareTransport.limitData
