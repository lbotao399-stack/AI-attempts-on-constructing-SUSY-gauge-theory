import ChargeSquare.Words

/-! Normality on a common domain makes the kernel of every positive power the ordinary kernel. -/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag

namespace ChargeSquare

open LatticeDag.Charges
variable {T : Theory} {A B : Module.End ℂ T.U.smooth}

def Adjoints (T : Theory) (A B : Module.End ℂ T.U.smooth) : Prop :=
  ∀ w v : T.U.smooth, ⟪(w : T.H), (B v : T.H)⟫_ℂ = ⟪(A w : T.H), (v : T.H)⟫_ℂ

theorem ker_aux (adj : Adjoints T A B) (cm : Commute A B)
    {v : T.U.smooth} (h : A v = 0) : B v = 0 := by
  have g : A (B v) = 0 := by rw [← Module.End.mul_apply, cm.eq, Module.End.mul_apply, h, map_zero]
  apply Subtype.ext
  change (B v : T.H) = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [adj, g, Submodule.coe_zero, inner_zero_left]

theorem ker_eq (adj : Adjoints T A B) (cm : Commute A B)
    {v : T.U.smooth} (h : Killed A v) : A v = 0 := by
  obtain ⟨n,hn⟩ := h
  induction n generalizing v with
  | zero => change v = 0 at hn; rw [hn, map_zero]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply] at hn
    have e := ker_aux adj cm (ih hn)
    apply Subtype.ext
    change (A v : T.H) = 0
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← adj, e, Submodule.coe_zero, inner_zero_right]

theorem zero_on_domain (hf : Fields T) (adj : Adjoints T A B) (cm : Commute A B)
    (kill : ∀ u ∈ T.localVectors, Killed A u) : A = 0 := by
  refine LinearMap.ext fun u => ortho hf _ fun v hv => ?_
  have z := ker_aux adj cm (ker_eq adj cm (kill v hv))
  change ⟪(v : T.H), (A u : T.H)⟫_ℂ = 0
  rw [← inner_conj_symm, ← adj, z, Submodule.coe_zero, inner_zero_right, map_zero]

end ChargeSquare

#print axioms ChargeSquare.ker_aux
#print axioms ChargeSquare.ker_eq
#print axioms ChargeSquare.zero_on_domain
