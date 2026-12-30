import TargetReconstruction.ChargeDomain.Baire
import TargetReconstruction.ChargeDomain.Closed

/-! # The domain of translation invariant charges -/

namespace TargetReconstruction
open Complex Paper Cone
open scoped ContDiff InnerProductSpace
noncomputable section

namespace Charge

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {E : T.domain →ₗ[ℂ] T.domain}

/-- The adjoint identity gives a bounded factor through an energy power. -/
theorem charge_factor (h : Wightman o T) (r : Regular T) (he : Energy E)
    (Q Qstar : T.domain →ₗ[ℂ] T.H)
    (ha : ∀ x y : T.domain, ⟪Qstar x, (y : T.H)⟫_ℂ = ⟪(x : T.H), Q y⟫_ℂ) :
    ∃ (N : ℕ) (L : T.H →L[ℂ] T.H), ∀ x, L ((E ^ N) x) = Q x := by
  obtain ⟨N, hN⟩ := baire_bound (coord E) (dense h E) (increasing h r he)
    (closed_coords h r he) Q Qstar (by simpa only [coord_zero] using ha)
  exact ⟨N, factor Q (coord E N) hN⟩

/-- A bounded map intertwining two orbits intertwines their time momenta. -/
theorem momentum_intertwine (r : Regular T) (x y : T.domain) (L : T.H →L[ℂ] T.H)
    (ho : orbit T x = L ∘ orbit T y) :
    T.momentum 3 x = L (T.momentum 3 y) := by
  have hd := ((L.restrictScalars ℝ).hasFDerivAt (x := orbit T y ((0 : ℝ) • unit 3))).comp_hasDerivAt
    0 (grad_gen r y (unit 3))
  have hg : gradient r x (unit 3) = L (gradient r y (unit 3)) := by
    apply HasDerivAt.unique (grad_gen r x (unit 3))
    exact hd.congr_of_eventuallyEq (.of_forall fun t => congrFun ho (t • unit 3))
  rw [Theory.momentum, Theory.momentum, HasDerivAt.deriv (grad_gen r x (unit 3)),
    HasDerivAt.deriv (grad_gen r y (unit 3)), hg, map_smul]

/-- Factoring translated charges through energy forces commutation with energy. -/
theorem charge_commute (r : Regular T) (he : Energy E) (Q : T.domain →ₗ[ℂ] T.domain)
    (N : ℕ) (L : T.H →L[ℂ] T.H)
    (hQ : ∀ x, L ((E ^ N) x) = Q x)
    (ho : ∀ x, orbit T (Q x) = L ∘ orbit T ((E ^ N) x)) :
    Commute E Q := by
  show E * Q = Q * E
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (E (Q x) : T.H) = Q (E x)
  rw [he _, momentum_intertwine r _ _ L (ho x), ← hQ x, ← map_add, ← he _, ← hQ (E x)]
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ', ← pow_succ]

end Charge

open Charge

/-- A translation invariant charge with a domain adjoint preserves smooth vectors with fixed energy loss. -/
theorem chargeDomain : ChargeDomain := by
  intro V _ _ o T h r Q Qstar ha ht
  obtain ⟨E, he, _⟩ := r.bounds
  obtain ⟨N, L, hL⟩ := charge_factor h r (E := E) he Q Qstar ha
  have ho (ψ : T.domain) : orbit T (Q ψ) = L ∘ orbit T ((E ^ N) ψ) := by
    funext a
    change T.poincare a 1 (Q ψ) = L (move h a ((E ^ N) ψ))
    rw [← pow_move h r (E := E) he, hL]
    exact ht a ψ _ rfl
  have hmem (ψ : T.domain) : Q ψ ∈ T.domain := by
    apply (r.smooth _).mpr
    change ContDiff ℝ ∞ (orbit T (Q ψ))
    rw [ho]
    exact (L.restrictScalars ℝ).contDiff.comp ((r.smooth _).mp ((E ^ N) ψ).property)
  let Q' := Q.codRestrict T.domain hmem
  have hcomm : Commute E Q' := charge_commute r he Q' N L hL ho
  refine ⟨Q', fun _ => rfl, ?_⟩
  intro F hf
  have hfe : F = E := LinearMap.ext fun x => Subtype.ext ((hf x).trans (he x).symm)
  subst F
  refine ⟨N, fun n => ⟨‖L‖, fun ψ => ?_⟩⟩
  rw [← Module.End.mul_apply, (hcomm.pow_left n).eq, Module.End.mul_apply,
    Nat.add_comm, pow_add, Module.End.mul_apply]
  change ‖Q ((E ^ n) ψ)‖ ≤ _
  rw [← hL]
  exact L.le_opNorm _

end
end TargetReconstruction
