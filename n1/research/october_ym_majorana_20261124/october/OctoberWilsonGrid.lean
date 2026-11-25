-- SPDX-License-Identifier: Apache-2.0
import OctoberFiniteLoopSum
import OctoberTransverseQuadrature
import OctoberExternalDifference

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.Laurent YM.Bloch YM.Exterior YM.RG YM.Precision YM.Stationary YM.Stationary.Audience
open Set
open scoped Topology ContDiff

/-- The external momentum in the actual finite Wilson Taylor coefficient is
    the real lattice frequency on the original Bloch grid. -/
theorem transverse_mode_grid {G : Gauge} {n : Side} {P : Link G n → ℝ} {F : Award G}
    (awards : Awards F P) (i : G.ColorIndex) (j : ℕ) (hj : 2*j ≤ n.val) :
    transverseMode P i j = (1/2:ℂ) * shop n (F (coord 1,i) (coord 1,i)
      (axes (((j:ℝ)*(2*Real.pi/n.val)) • (step (0:Axis) : Track)))) := by
  let q : Site n := wrap n (fun a => if a=0 then (j:ℤ) else 0)
  have hn : 0 < n.val := n.property
  have liftq : lift q = fun a : Axis => if a=0 then (j:ℤ) else 0 := by
    apply lift_eq_iff.mpr
    refine ⟨rfl,fun a => ?_⟩
    by_cases ha : a=0 <;> simp only [ha,if_true,if_false] <;> omega
  have frequency : mon q = axes (((j:ℝ)*(2*Real.pi/n.val)) • (step (0:Axis) : Track)) := by
    funext a
    by_cases ha : a=0
    · subst a
      simp [mon,reciprocal,liftq,axes,step,div_eq_mul_inv]
      ring
    · simp [mon,reciprocal,liftq,axes,step,ha]
  have value := awards (coord 1,i) (coord 1,i) (-q) q
  rw [if_pos (neg_add_cancel q),frequency] at value
  have waves : glyph (m:=n) ![-q,q] ![i,i] ![coord 1,coord 1] =
      ![relay (-q) (coord 1,i),relay q (coord 1,i)] := by funext a; fin_cases a <;> rfl
  change noteAt P 2 (glyph (m:=n) ![-q,q] ![i,i] ![coord 1,coord 1]) / (cents n : ℂ) = _
  rw [noteAt,_root_.smul_apply,smul_eq_mul,waves,value]
  have nz : (cents n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr cents_pos.ne'
  rw [show Nat.factorial 2=2 from rfl,Nat.cast_ofNat]
  field_simp

/-- The same fixed bare vertices provide the full two-wave Fourier identity
    for every positive regulator and top path. -/
theorem bare_wilson_awards (G : Gauge) :
    ∃ (σ M : ℝ) (H : Jar G), 0 < σ ∧ 0 ≤ M ∧ H.fees σ M ∧ H.grey ∧
      ∀ (n : Side) (p : Clip) (R : PathData G),
        (∀ j ≤ 4, SameJet j (mainTerm p R ∘ (represent (n:=n))) (Wilson.energy ∘ represent)) →
      ∀ μ : ℝ, 0 < μ → Awards (amena μ G H.cast) (PoleTest (n:=n) p R μ) := by
  obtain ⟨σ,M,H,hσ,hM,fees,wilson,formula⟩ := finite_wilson_loop_sum G
  refine ⟨σ,M,H,hσ,hM,fees,wilson,fun n p R peak μ pos i j k l => ?_⟩
  rw [formula n p R peak μ pos i j k l]
  split
  · simp only [shop,amena,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [mul_inv_cancel_left₀ (by exact_mod_cast (cents_pos (m:=n)).ne')]
  · rfl

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.transverse_mode_grid
#print axioms OctoberRecovery.Stationary.bare_wilson_awards
