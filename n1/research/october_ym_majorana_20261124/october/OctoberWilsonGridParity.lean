-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonGrid

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.Wilson YM.RG YM.Precision YM.Laurent YM.Bloch YM.Exterior YM.Stationary
open scoped Topology ContDiff

/-- The opposite pair of actual waves can be interchanged in the original
    analytic Hessian. The whole complex response is equal. -/
theorem wilson_shop_grid_even {G : Gauge} {n : Side} {P : Link G n → ℝ} {F : Award G}
    (awards : Awards F P) (regular : AnalyticAt ℝ P 0) (i : Loc G 1) (q : Site n) :
    shop n (F i i (mon (-q))) = shop n (F i i (mon q)) := by
  let d : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let waves := ![relay (-q) i,relay q i]
  have swap : ![relay q i,relay (-q) i] = waves ∘ d := funext fun a => by fin_cases a <;> rfl
  have identity : beat P 0 2 ![relay q i,relay (-q) i] = beat P 0 2 waves := by
    rw [beat_as_cost,_root_.smul_apply,_root_.smul_apply,swap,note_perm P regular waves d]
  have left := awards i i q (-q)
  have right := awards i i (-q) q
  rw [if_pos (add_neg_cancel q)] at left
  rw [if_pos (neg_add_cancel q)] at right
  exact mul_left_cancel₀ (by exact_mod_cast (cents_pos (m:=n)).ne')
    (left.symm.trans (identity.trans right))

private theorem shop_external_rolls {A : Momentum → Momentum → ℂ} {σ C : ℝ} (n : Side)
    (h : Firm σ C (starTrack A)) {p p' : Momentum} (real : star p=p) (shift : rolls p p') :
    shop n (A p) = shop n (A p') := by
  unfold shop
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  let u := Sum.elim p (mon x)
  let v := Sum.elim p' (mon x)
  have hu : star u=u := by
    funext z
    cases z with
    | inl j => exact congr_fun real j
    | inr j => exact congr_fun (real_frequency x) j
  have rolled : rolls u v := by
    obtain ⟨z,hz⟩ := shift
    refine ⟨Sum.elim z 0,?_⟩
    funext w
    cases w with
    | inl j => exact congr_fun hz j
    | inr j => simp [u,v,reciprocal]
  exact rolled.apply h (h.in_range hu)

/-- Exact evenness on the unrestricted integer mesh. The reciprocal-period
    identity also covers aliased modes and either Nyquist representative. -/
theorem wilson_shop_integer_even {G : Gauge} {n : Side} {P : Link G n → ℝ} {F : Award G}
    (awards : Awards F P) (regular : AnalyticAt ℝ P 0) (i : Loc G 1) {σ C : ℝ}
    (firm : Firm σ C (starTrack (F i i))) (j : ℤ) :
    let p := axes (((j:ℝ)*(2*Real.pi/n.val)) • (step (0:Axis) : Track))
    shop n (F i i (-p)) = shop n (F i i p) := by
  intro p
  let z : Cover := fun a => if a=0 then j else 0
  let q := wrap n z
  have phase : ((n.val:ℂ)⁻¹ • reciprocal z) = p := by
    funext a
    by_cases ha : a=0
    · subst a
      simp [p,z,reciprocal,axes,step,div_eq_mul_inv]
      ring
    · simp [p,z,reciprocal,axes,step,ha]
  have pos : rolls (mon q) p := by
    rw [← phase]
    have he := (alias_roll (L:=n) 0 z 0).symm
    simpa only [aliasAt,zero_add,mon_zero,smul_zero,add_zero] using he
  exact (shop_external_rolls n firm (real_frequency (-q)) pos.flip_sign).symm.trans
    ((wilson_shop_grid_even awards regular i q).trans (shop_external_rolls n firm (real_frequency q) pos))

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.wilson_shop_grid_even
#print axioms OctoberRecovery.Stationary.wilson_shop_integer_even
