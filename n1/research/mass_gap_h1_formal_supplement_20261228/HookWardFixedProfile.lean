import XuGap.HookWord

/-! Finite-radius Ward directly from the actual canonical-profile stress
normalization, as in Application(6). No eventual threshold is needed. -/
noncomputable section
open Filter Topology Set
namespace XuGap

variable {M : Type*} [AddCommGroup M] [Module ℝ M]
    {K : Set Momentum}
    {D : TripleIndex → HookFn →ₗ[ℝ] M}
    {B : RaisedStress M K} {J : DualCurrent M K} {c : ℝ}
    {P : HookIdx → M} {R : ℝ}

theorem WeakHook.ward_of_canonical_profile (hd : WeakHook D B J c)
    (hr : 0 < R) (hs : apart (hookShell R) K)
    (hp : ∀ j, B.T j 0 (hookChi R * hookD 0 (hookTheta R)) = P j)
    (a : HookIdx → ℝ) :
    hookCharge D a R = ∑ j, a j • P j := by
  have h := hd.to_ordinary hr hs a
  simp only [hp] at h
  unfold hookCharge
  simp only [Fintype.sum_prod_type,hookComponent,map_smul,← hookTest_scale hr]
  exact h

variable {U : Type*} [Ring U] [Algebra ℂ U]
    {D' : TripleIndex → HookFn →ₗ[ℝ] U} {P' : HookIdx → U}
    {A : U} {B' : RaisedStress U K} {J' : DualCurrent U K}

theorem hook_ward_identity_canonical {R : ℝ} (hr : 0 < R)
    (hs : apart (hookShell R) K)
    (hd : WeakHook (fun p => (probeWord A).comp (D' p)) B' J' c)
    (hp : ∀ j, B'.T j 0 (hookChi R * hookD 0 (hookTheta R)) = probeWord A (P' j))
    (j : HookIdx) :
    Complex.I • (coordinateCharge D' j R * A - A * coordinateCharge D' j R) =
      Complex.I • (P' j * A - A * P' j) := by
  have e := hd.ward_of_canonical_profile hr hs hp
    (fun i => if i = j then 1 else 0)
  change probeWord A (coordinateCharge D' j R) = probeWord A (P' j)
  simp only [coordinateCharge,hookCharge,map_sum]
  simpa only [hookCharge,LinearMap.comp_apply,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] using e

theorem hook_translates_canonical {r R : ℝ} (hr : 0 < R)
    (hcone : K ⊆ localCone r) (h : r < R)
    (hd : WeakHook (fun p => (probeWord A).comp (D' p)) B' J' c)
    (hp : ∀ j, B'.T j 0 (hookChi R * hookD 0 (hookTheta R)) = probeWord A (P' j))
    (j : HookIdx) : Commute (coordinateCharge D' j R - P' j) A := by
  have hs : apart (hookShell R) K := fun x hx y hy =>
    hookShell_apart h x hx y (hcone hy)
  have e := smul_right_injective _ Complex.I_ne_zero
    (hook_ward_identity_canonical hr hs hd hp j)
  show (coordinateCharge D' j R - P' j) * A =
    A * (coordinateCharge D' j R - P' j)
  rw [sub_mul,mul_sub,← sub_eq_zero,sub_sub_sub_comm,e,sub_self]

#print axioms XuGap.WeakHook.ward_of_canonical_profile
#print axioms XuGap.hook_ward_identity_canonical
#print axioms XuGap.hook_translates_canonical
end XuGap
