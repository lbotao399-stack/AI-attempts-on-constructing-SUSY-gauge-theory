-- SPDX-License-Identifier: Apache-2.0
import OctoberWalkRibbon

/-! The defect of a backward segment is the rebased inverse of the same plaquette. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Lattice YM.Wilson

private theorem square_product {G : Gauge} (U : CoverConfig G) (x : Cover) (i j : Axis) :
    travel U x (square i j) = U (x,i)*U (x+step i,j)*(U (x+step j,i))⁻¹*(U (x,j))⁻¹ := by
  have last : x+step i+step j-step i=x+step j := by abel
  have next : x+step i+step j+-step i=x+step j := by abel
  simp only [square,travel,Step.vec_pos,Step.vec_neg,Step.pos_read,Step.neg_read,
    last,next,add_sub_cancel_right,mul_one,mul_assoc]

theorem directed_ribbon_face {G : Gauge} (U : CoverConfig G) (x : Cover) (d : Step) (j : Axis) :
    G.chord (d.read U x * U (x+d.vec,j) *
      (d.read (fun e => U (e.1+step j,e.2)) x)⁻¹ * (U (x,j))⁻¹) =
    G.chord (travel U (d.used x).1 (square d.dir j)) := by
  rcases d with ⟨i,flag⟩
  cases flag
  · simp [Step.read,Step.used,Step.vec,square_product]
  · simp only [Step.read,Step.used,Step.vec,if_true,inv_inv,← sub_eq_add_neg,square_product,
      sub_add_cancel]
    rw [← G.chord_inv (U (x-step i,i)*U (x,j)*(U (x-step i+step j,i))⁻¹*(U (x-step i,j))⁻¹)]
    rw [← G.chord_conj ((U (x-step i,i))⁻¹) ((U (x-step i,i)*U (x,j)*(U (x-step i+step j,i))⁻¹*(U (x-step i,j))⁻¹)⁻¹)]
    congr 1
    group

theorem walk_plaquette_ribbon {G : Gauge} (U : CoverConfig G) (x : Cover) (w : Walk) (j : Axis) :
    G.chord (travel U x w * U (stop x w,j) *
      (travel (fun e => U (e.1+step j,e.2)) x w)⁻¹ * (U (x,j))⁻¹) ≤
      (List.zipWith (fun d y => G.chord (travel U (d.used y).1 (square d.dir j))) w (visits x w)).sum := by
  have h := walk_ribbon_chord U (fun e => U (e.1+step j,e.2)) (fun y => U (y,j)) x w
  simpa only [directed_ribbon_face] using h

#print axioms directed_ribbon_face
#print axioms walk_plaquette_ribbon
end OctoberRecovery
