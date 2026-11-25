-- SPDX-License-Identifier: Apache-2.0
import YM.Next.STATIONARY.Lift.Ward
import YM.Lattice.Support
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.Exterior YM.Precision YM.Stationary

/-- On the periodic October lattice, the complex site gradient vanishes
    exactly on spatially constant colors. This includes the one-site torus. -/
theorem gradient_kernel_const (G : Gauge) (n : Side) (f : Lines G n 0 → ℂ) :
    gradientA G n f = 0 ↔ ∀ x i, f (x,vac,i) = f (0,vac,i) := by
  constructor
  · intro h x i
    have shift (z : Site n) (a : Axis) : f (z+step a,vac,i) = f (z,vac,i) := by
      have hz := congrFun h (z,coord a,i)
      simpa [gradientA,← coord_map,sub_eq_zero] using hz
    have walk (z : Site n) (w : Walk) : f (stop z w,vac,i) = f (z,vac,i) := by
      induction w generalizing z with
      | nil => rfl
      | cons d w ih =>
        rw [stop,ih]
        rcases d with ⟨a,b⟩
        cases b with
        | false => exact shift z a
        | true =>
          have back := shift (z-step a) a
          change f (z + -step a,vac,i) = f (z,vac,i)
          rw [sub_add_cancel] at back
          simpa only [sub_eq_add_neg] using back.symm
    let w := route (lift (0:Site n)) (lift x) 1
    have endAt : stop (0:Site n) w = x := calc
      _ = stop (wrap n (lift (0:Site n))) w := by rw [wrap_lift]
      _ = wrap n (stop (lift (0:Site n)) w) := (wrap_stop_cover ..).symm
      _ = x := by unfold w; rw [route_end,wrap_lift]
    exact endAt ▸ walk 0 w
  · intro h
    funext z
    change f (_,vac,z.2.2) - f (_,vac,z.2.2) = 0
    exact sub_eq_zero.mpr ((h _ _).trans (h _ _).symm)

/-- The discrete gauge directions and their quotient have their exact complex
    dimensions. The constant site mode is retained in the rank count. -/
theorem wilson_gauge_quotient_rank (G : Gauge) (n : Side) :
    let D := gradientA (R:=ℂ) G n
    Module.finrank ℂ (LinearMap.ker D) = G.lieDim ∧
    Module.finrank ℂ (LinearMap.range D) + G.lieDim = n.val^4 * G.lieDim ∧
    Module.finrank ℂ ((Lines G n 1 → ℂ) ⧸ LinearMap.range D) = (3*n.val^4+1)*G.lieDim := by
  intro D
  let e : LinearMap.ker D ≃ₗ[ℂ] (G.ColorIndex → ℂ) := {
    toFun := fun f i => f.val (0,vac,i)
    invFun := fun c => ⟨fun z => c z.2.2, (gradient_kernel_const G n _).2 (fun _ _ => rfl)⟩
    left_inv := by
      intro f
      apply Subtype.ext
      funext z
      obtain ⟨x,d,i⟩ := z
      rw [vac_only d]
      exact ((gradient_kernel_const G n f.val).1 f.property x i).symm
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have ker := e.finrank_eq
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at ker
  have vacCard : Fintype.card (TypeFace 0) = 1 := by
    exact Fintype.card_eq_one_iff.mpr ⟨vac,vac_only⟩
  have axisCard : Fintype.card (TypeFace 1) = 4 := (Fintype.card_congr axisEquiv).symm.trans (by decide)
  have nr := D.finrank_range_add_finrank_ker
  have nq := (LinearMap.range D).finrank_quotient_add_finrank
  simp only [Module.finrank_fintype_fun_eq_card,Lines,Loc,YM.Bloch.Co,Fintype.card_prod,site_card,
    Fintype.card_fin,vacCard,axisCard,one_mul,ker] at nr nq
  refine ⟨ker,nr,?_⟩
  nlinarith only [nr,nq]

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.gradient_kernel_const
#print axioms OctoberRecovery.Stationary.wilson_gauge_quotient_rank
