-- SPDX-License-Identifier: Apache-2.0
import OctoberBareVertexOrders

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Bloch YM.Lattice YM.Wilson YM.RG YM.Precision YM.Exterior YM.Stationary YM.Laurent
namespace VertexOrders
variable {ι α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {σ P v u : ℝ}
private theorem realweight {F : Film ι α β} {A B C : ℝ} (hv : 0 ≤ v)
    (h : VertexOrders F σ A B C) :
    VertexOrders (F.weight (v:ℂ)) σ (v*A) (v*B) (v*C) := by
  simpa only [Complex.norm_real,Real.norm_of_nonneg hv] using h.weight (v:ℂ)

theorem regulated_inverse {F : Film ι α α} (hP : 0 ≤ P) (hv : 0 ≤ v)
    (hu : 1 ≤ u) (cancel : v*u=1)
    (h : Charges (Slab.basic _) (Slab.basic _) F σ P)
    (f : Freezer (Slab.basic _) (Slab.basic _) F.tab σ (2*u)) :
    let T := 2+4*P+16*P^2
    VertexOrders (F.back.weight (v:ℂ)) σ T (T*u) (T*u^2) := by
  intro T
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hu2 : u ≤ u^2 := by nlinarith only [mul_le_mul_of_nonneg_right hu hu0]
  have hT0 : 2 ≤ T := by dsimp [T]; nlinarith only [hP,sq_nonneg P]
  have hT1 : 4*P ≤ T := by dsimp [T]; nlinarith only [sq_nonneg P]
  have hT2 : 16*P^2+4*P ≤ T := by dsimp [T]; linarith
  apply (realweight hv ((same h).back f)).mono
  · calc
      _ = 2*(v*u) := by ring
      _ = 2 := by rw [cancel,mul_one]
      _ ≤ _ := hT0
  · calc
      _ = (v*u)*(4*P*u) := by ring
      _ = 4*P*u := by rw [cancel,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hT1 hu0
  · calc
      _ = (v*u)*(16*P^2*u^2+4*P*u) := by ring
      _ = 16*P^2*u^2+4*P*u := by rw [cancel,one_mul]
      _ ≤ 16*P^2*u^2+4*P*u^2 := by gcongr
      _ = (16*P^2+4*P)*u^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hT2 (sq_nonneg _)

theorem triple_orders {F : Film ι α α} (hP : 0 ≤ P) (hu : 0 ≤ u)
    (h : VertexOrders F σ P (P*u) (P*u^2)) :
    let T := 4*(4*P*P)*P
    VertexOrders (tripleFilm F) σ T (T*u) (T*u^2) :=
  homogeneous_pay (by positivity) hP hu (homogeneous_pay hP hP hu h h) h

theorem realweight_orders {F : Film ι α β} (hv : 0 ≤ v)
    (h : VertexOrders F σ P (P*u) (P*u^2)) :
    VertexOrders (F.weight (v:ℂ)) σ (v*P) ((v*P)*u) ((v*P)*u^2) := by
  simpa only [mul_assoc] using realweight hv h

theorem reference_with_regulator {F R : Film ι α β} {J : ℝ} (hJ : 0 ≤ J) (hP : 0 ≤ P)
    (fv : v ≤ 1) (hu : 1 ≤ u) (cancel : v*u=1)
    (h : Charges (Slab.basic _) (Slab.basic _) F σ J)
    (r : VertexOrders R σ (v*P) ((v*P)*u) ((v*P)*u^2)) :
    VertexOrders (F.plus R) σ (J+P) (J+P) ((J+P)*u) := by
  apply ((same h).plus r).mono
  · exact add_le_add le_rfl (mul_le_of_le_one_left hP fv)
  · apply le_of_eq
    calc
      _ = J+P*(v*u) := by ring
      _ = _ := by rw [cancel,mul_one]
  · calc
      _ = J+(P*u)*(v*u) := by ring
      _ = J+P*u := by rw [cancel,mul_one]
      _ ≤ J*u+P*u := add_le_add (le_mul_of_one_le_right hJ hu) le_rfl
      _ = _ := by ring

theorem figure_two_legs {F : Film ι α α} (hs : 0 < σ)
    (h : VertexOrders F σ P P (P*u)) (f : Freezer (Slab.basic _) (Slab.basic _) F.tab σ (2048*u))
    (i j) : Firm (σ/2) (((Fintype.card α:ℝ)*(2048*P+2048^2*P^2))*u^2)
      (starTrack (F.figure i j)) := by
  convert h.figure f hs i j using 1
  ring

end VertexOrders
end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.VertexOrders.regulated_inverse
#print axioms OctoberRecovery.Stationary.VertexOrders.reference_with_regulator
#print axioms OctoberRecovery.Stationary.VertexOrders.figure_two_legs
