-- SPDX-License-Identifier: Apache-2.0
import OctoberBareGhostVertex
import YM.Next.STATIONARY.OneLoop.Bubbles

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open Function YM YM.Lattice YM.RG YM.Exterior YM.Precision YM.Wilson YM.Bloch YM.Laurent
  YM.Stationary YM.Stationary.Audience Matrix

/-- The full finite-momentum ghost bubble with its two regulated insertions. -/
theorem bare_ghost_bubble {ι : Type} {G : Gauge} (S : Burst ι (Fslot G)) (b : G.ColorIndex)
    (i : ι) (t μ : ℝ) (hm : 0 < μ) (small : μ ≤ 1) (simple : G.Simple)
    (boost : S.boost i=step 0) (mark : S.mark i=(coord 1,b)) :
    let k := axes (S.lens i)
    let p := axes (t • step (0:Axis) : Track)
    let x := (soda μ k)⁻¹
    let y := (soda μ (k+p))⁻¹
    (lowerJet S (fun _ => coring G μ) i t).trace =
      4*(G.casimir:ℂ)*(Real.sin (S.lens i 1):ℂ)^2 *
      (1-(μ:ℂ)^20*x*y*(x^2+x*y+y^2)*(x^6+x^3*y^3+y^6))^2 /
      (throne μ k * throne μ (k+p)) := by
  intro k p x y
  let D (x y : ℂ) := 1-(μ:ℂ)^20*x*y*(x^2+x*y+y^2)*(x^6+x^3*y^3+y^6)
  let z : ℂ := -2*Complex.I*(Real.sin (S.lens i 1):ℂ)
  have hp : star p=p := axes_real _
  have hk : star k=k := axes_real _
  have hq : star (k+p)=k+p := by rw [star_add,hk,hp]
  have p1 : p 1=0 := by simp [p,axes,step]
  have inv (q : Momentum) (hr : star q=q) :
      ((coring G μ).tab q)⁻¹=(throne μ q)⁻¹ • 1 := by
    have positive : 0 < ‖throne μ q‖ :=
      lt_of_lt_of_le (mul_pos (by norm_num) (peb_pos q hm)) (throne_pays hr hm)
    rw [flakeTabs hm small q (YM.Work.F07.realStrip _ (by positivity) hr),throneF,
      inverse_stamp _ (norm_pos_iff.mp positive)]
  have raw (q d : Momentum) (d1 : d 1=0) (q1 : q 1=k 1) :
      (quarry G).spot (coord 1,b) d q = z • shunt (tintX b) := by
    ext ⟨a,u⟩ ⟨c,v⟩
    rw [vac_only a,vac_only c,quarry_ghost_phase]
    change (Complex.exp (Complex.I * -((q 1)+(d 1)))-1 -
      (Complex.exp (Complex.I*(q 1))-1))*tintX b u v = z*tintX b u v
    rw [d1,add_zero,q1]
    congr 1
    change _ = -2*Complex.I*(Real.sin (S.lens i 1):ℂ)
    rw [Complex.ofReal_sin,Complex.sin]
    change Complex.exp (Complex.I * -(↑(S.lens i 1))) - 1 - (Complex.exp (Complex.I * ↑(S.lens i 1))-1) = _
    rw [mul_comm Complex.I (-(S.lens i 1:ℂ)),mul_comm Complex.I (S.lens i 1:ℂ)]
    linear_combination (Complex.exp (-(S.lens i 1:ℂ)*Complex.I)-Complex.exp ((S.lens i 1:ℂ)*Complex.I)) * Complex.I_mul_I
  have topo : (coring G μ).spot (coord 1,b) p k =
      (D x y*z) • shunt (tintX b) := by
    rw [coring_vertex hm _ _ _ hk hp,raw k p p1 rfl,smul_smul]
  have rev : (coring G μ).spot (coord 1,b) (-p) (k+p) =
      (D x y*z) • shunt (tintX b) := by
    have neg : star (-p)=-p := by rw [star_neg,hp]
    have neg1 : (-p) 1=0 := by rw [Pi.neg_apply,p1,neg_zero]
    have sum1 : (k+p) 1=k 1 := by rw [Pi.add_apply,p1,add_zero]
    rw [coring_vertex hm _ _ _ hq neg,raw (k+p) (-p) neg1 sum1,smul_smul,add_neg_cancel_right]
    change (D y x*z) • _ = _
    have symm : D y x=D x y := by unfold D; ring
    rw [symm]
  simp only [lowerJet,carre,coup,boltA,boltB,storm,boomY,heatXp,boost,mark]
  change trace (((coring G μ).tab k)⁻¹ * (coring G μ).spot (coord 1,b) (-p) (k+p) *
      ((coring G μ).tab (k+p))⁻¹ * (coring G μ).spot (coord 1,b) p k) = _
  rw [inv k hk,inv (k+p) hq,topo,rev]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,smul_smul,
    Matrix.trace_smul,shuntTrace,tintTrace b simple,smul_eq_mul]
  change _ = 4*(G.casimir:ℂ)*(Real.sin (S.lens i 1):ℂ)^2*(D x y)^2 / _
  simp only [z,div_eq_mul_inv,_root_.mul_inv_rev]
  linear_combination -4*(G.casimir:ℂ)*(Real.sin (S.lens i 1):ℂ)^2*
    (D x y)^2*(throne μ k)⁻¹*(throne μ (k+p))⁻¹ * Complex.I_mul_I

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.bare_ghost_bubble
