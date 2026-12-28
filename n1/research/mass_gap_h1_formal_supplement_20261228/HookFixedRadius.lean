import XuGap.HookWord

/-! Fixed-radius normalization from the same ordinary stress, by locality
and conservation. No uniform eventual threshold for the probe is assumed. -/
noncomputable section
open Filter Topology Set
namespace XuGap

theorem hookExterior_apart_point {r R : ℝ} (hr : r < R)
    {x y : Momentum} (ht : |timePart x| ≤ R)
    (hs : 2*R ≤ ‖spatialPart x‖) (hy : y ∈ localCone r) :
    2 * (x 0-y 0)^2 < ‖x-y‖^2 := by
  change ‖timePart y‖ + ‖spatialPart y‖ ≤ r at hy
  have h : ‖timePart x‖ ≤ R := ht
  have hlt : ‖timePart (x-y)‖ < ‖spatialPart (x-y)‖ := by
    rw [map_sub,map_sub]
    linarith [norm_sub_le (timePart x) (timePart y),
      norm_sub_norm_le (spatialPart x) (spatialPart y)]
  have he : ‖x-y‖^2 = ‖timePart (x-y)‖^2 + ‖spatialPart (x-y)‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,PiLp.norm_sq_eq_of_L2]
    rfl
  have e : (x 0-y 0)^2 = ‖timePart (x-y)‖^2 := (sq_abs _).symm
  rw [he,e,two_mul]
  exact add_lt_add_left (pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)) _

theorem hookTheta_sub_strip {R R' : ℝ} (hr : 0 < R) (hrr : R ≤ R') :
    InStrip R' (hookTheta R - hookTheta R') := by
  have hr' : 0 < R' := hr.trans_le hrr
  intro x hx
  change hookStep R (timePart x) - hookStep R' (timePart x) = 0
  rcases lt_abs.mp hx with hx|hx
  · rw [hookStep_late hr (hrr.trans hx.le),hookStep_late hr' hx.le,sub_self]
  · have ht : timePart x ≤ 0 := by linarith
    rw [hookStep_early hr ht,hookStep_early hr' ht,sub_self]

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {K : Set Momentum}
    (B : RaisedStress M K)

theorem RaisedStress.change_time {R R' : ℝ} (hr : 0 < R) (hrr : R ≤ R')
    (hs : apart (hookShell R') K) (j : HookIdx) :
    B.T j 0 (hookChi R' * hookD 0 (hookTheta R)) =
      B.T j 0 (hookChi R' * hookD 0 (hookTheta R')) := by
  have hr' : 0 < R' := hr.trans_le hrr
  have hf := hookTheta_sub_strip hr hrr
  have hc := B.conserve j _ (hookChi_compact hr' hf)
  have ep (k : HookIdx) := (B.locality j k).parts hr' hs hf k
  have h : (∑ k, B.T j k (hookChi R' * hookD k (hookTheta R - hookTheta R'))) = 0 := by
    simpa only [ep] using hc
  rw [Finset.sum_eq_single (0 : HookIdx)] at h
  · simpa only [map_sub,mul_sub,sub_eq_zero] using h
  · intro k _ hk
    simp [map_sub,hookD_theta_away R hk,hookD_theta_away R' hk]
  · simp

theorem RaisedStress.change_wall {r R R' : ℝ} (hr : 0 < R)
    (hrr : R ≤ R') (hcone : K ⊆ localCone r) (h : r < R) (j : HookIdx) :
    B.T j 0 (hookChi R * hookD 0 (hookTheta R)) =
      B.T j 0 (hookChi R' * hookD 0 (hookTheta R)) := by
  have hr' : 0 < R' := hr.trans_le hrr
  let f := (hookChi R - hookChi R') * hookD 0 (hookTheta R)
  let L := (hookInside R' ∩ {x | |timePart x| ≤ R}) ∩
    {x | 2 * R ≤ ‖spatialPart x‖}
  have hL : IsCompact L :=
    ((hookInside_compact R').inter_right
      (isClosed_le timePart.continuous.abs continuous_const)).inter_right
        (isClosed_le continuous_const spatialPart.continuous.norm)
  have hsub : Function.support f.val ⊆ L := by
    intro x hx
    change ((hookChi R).val x - (hookChi R').val x) *
      (hookD 0 (hookTheta R)).val x ≠ 0 at hx
    have ht : |timePart x| ≤ R := by
      by_contra! ht
      exact hx (by rw [hook_strip_theta hr 0 x ht,mul_zero])
    have ho : ‖spatialPart x‖ ≤ 3*R' := by
      by_contra! ho
      exact hx (by rw [hookChi_zero hr x (by linarith),hookChi_zero hr' x ho.le,
        sub_self,zero_mul])
    have hi : 2*R ≤ ‖spatialPart x‖ := by
      by_contra! hi
      exact hx (by rw [hookChi_one hr x hi.le,hookChi_one hr' x (by linarith),
        sub_self,zero_mul])
    exact ⟨⟨⟨ht.trans hrr,ho⟩,ht⟩,hi⟩
  have hs : tsupport f.val ⊆ L := closure_minimal hsub hL.isClosed
  have hz := (B.locality j 0) f (HasCompactSupport.of_support_subset_isCompact hL hsub)
    (fun x hx y hy => hookExterior_apart_point h (hs hx).1.2 (hs hx).2 (hcone hy))
  simpa only [f,sub_mul,map_sub,sub_eq_zero] using hz

theorem RaisedStress.profile_fixed {r R : ℝ} {P : HookIdx → M}
    (hr : 0 < R) (hcone : K ⊆ localCone r) (h : r < R)
    (hp : ∀ᶠ R' in atTop, StressLaw B P R') (j : HookIdx) :
    B.T j 0 (hookChi R * hookD 0 (hookTheta R)) = P j := by
  obtain ⟨R',hP,hRR'⟩ := (hp.and (eventually_ge_atTop R)).exists
  have hr' : 0 < R' := hr.trans_le hRR'
  have hs : apart (hookShell R') K := fun x hx y hy =>
    hookShell_apart (h.trans_le hRR') x hx y (hcone hy)
  calc
    _ = B.T j 0 (hookChi R' * hookD 0 (hookTheta R)) :=
      B.change_wall hr hRR' hcone h j
    _ = B.T j 0 (hookChi R' * hookD 0 (hookTheta R')) :=
      B.change_time hr hRR' hs j
    _ = P j := hP.profile hr' j

variable {D : TripleIndex → HookFn →ₗ[ℝ] M}
    {J : DualCurrent M K} {c : ℝ} {P : HookIdx → M} {R : ℝ}

theorem WeakHook.ward_of_profile (hd : WeakHook D B J c)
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

theorem hook_ward_identity_fixed {r R : ℝ} (hr : 0 < R)
    (hcone : K ⊆ localCone r) (h : r < R)
    (hd : WeakHook (fun p => (probeWord A).comp (D' p)) B' J' c)
    (hp : ∀ᶠ R' in atTop, StressLaw B' (fun i => probeWord A (P' i)) R')
    (j : HookIdx) :
    Complex.I • (coordinateCharge D' j R * A - A * coordinateCharge D' j R) =
      Complex.I • (P' j * A - A * P' j) := by
  have hs : apart (hookShell R) K := fun x hx y hy =>
    hookShell_apart h x hx y (hcone hy)
  have e := WeakHook.ward_of_profile B' hd hr hs (B'.profile_fixed hr hcone h hp)
    (fun i => if i = j then 1 else 0)
  change probeWord A (coordinateCharge D' j R) = probeWord A (P' j)
  simp only [coordinateCharge,hookCharge,map_sum]
  simpa only [hookCharge,LinearMap.comp_apply,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] using e

theorem hook_translates_fixed {r R : ℝ} (hr : 0 < R)
    (hcone : K ⊆ localCone r) (h : r < R)
    (hd : WeakHook (fun p => (probeWord A).comp (D' p)) B' J' c)
    (hp : ∀ᶠ R' in atTop, StressLaw B' (fun i => probeWord A (P' i)) R')
    (j : HookIdx) : Commute (coordinateCharge D' j R - P' j) A := by
  have e := smul_right_injective _ Complex.I_ne_zero
    (hook_ward_identity_fixed hr hcone h hd hp j)
  show (coordinateCharge D' j R - P' j) * A =
    A * (coordinateCharge D' j R - P' j)
  rw [sub_mul,mul_sub,← sub_eq_zero,sub_sub_sub_comm,e,sub_self]

#print axioms XuGap.hookExterior_apart_point
#print axioms XuGap.hookTheta_sub_strip
#print axioms XuGap.RaisedStress.change_time
#print axioms XuGap.RaisedStress.change_wall
#print axioms XuGap.RaisedStress.profile_fixed
#print axioms XuGap.WeakHook.ward_of_profile
#print axioms XuGap.hook_ward_identity_fixed
#print axioms XuGap.hook_translates_fixed
end XuGap
