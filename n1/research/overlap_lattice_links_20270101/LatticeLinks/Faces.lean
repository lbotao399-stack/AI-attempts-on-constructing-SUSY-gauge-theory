import LatticeLinks.Split

/-! Face estimates including the third child crossing an old site boundary. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
open AffineLinks IndexFour
namespace LatticeLinks

variable {X : Type} (S : Sites X) (μ : Fin 4) (U : Links X)

variable {b e : ℝ} {i j : Fin 4}

theorem parallel_face (hb : b ∈ Icc (0:ℝ) 1) (h : Defect S U (b/96))
    (hi : i ≠ μ) (hj : j ≠ μ) (x : X) (k : Fin 3)
    (bottom : flat S U x i j ≤ e) (top : flat S U (S.step μ x) i j ≤ e) :
    flat (S.split μ) (links S μ U) (x,k) i j ≤ e+b/4608 := by
  rw [flat,step_off S μ hi,step_off S μ hj,beside S μ U hi,beside S μ U hj,
    beside S μ U hj,beside S μ U hi]
  have u (y : X) (ν : Fin 4) : gap (U (y,ν)) (upper S μ U y ν) ≤ b/96 := by
    rw [upper_gap]
    exact (defect_iff S U).mp h y μ ν
  rw [← upper_flat S μ U] at top
  exact transverse hb (height k) (u x i) (u _ j) (u x j) (u _ i) bottom top

theorem vertical_face (hb : b ∈ Icc (0:ℝ) 1) (h : Defect S U (b/96))
    (hi : i ≠ μ) (x : X) (k : Fin 3) :
    flat (S.split μ) (links S μ U) (x,k) μ i ≤ flat S U x μ i / 3 + b/4608 := by
  rw [flat,step_axis,step_off S μ hi,on_axis,on_axis,beside S μ U hi]
  have z : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases z with rfl|rfl|rfl
  · have j : forward S μ (x,0) = (x,1) := rfl
    rw [j, if_neg (by decide : (0:Fin 3) ≠ 2),if_neg (by decide : (0:Fin 3) ≠ 2),one_mul,mul_one,beside S μ U hi,gap_symm]
    exact line_step S μ U hb h x i (height 0) (height 1) (by norm_num)
  · have j : forward S μ (x,1) = (x,2) := rfl
    rw [j, if_neg (by decide : (1:Fin 3) ≠ 2),if_neg (by decide : (1:Fin 3) ≠ 2),one_mul,mul_one,beside S μ U hi,gap_symm]
    exact line_step S μ U hb h x i (height 1) (height 2) (by norm_num)
  · have j : forward S μ (x,2) = (S.step μ x,0) := rfl
    rw [j,if_pos rfl,beside S μ U hi,Fin.val_zero,Nat.cast_zero,zero_div,start]
    have a := line_step S μ U hb h x i (height 2) (s := 1) (by norm_num) (by norm_num)
    rw [finish,upper,AffineLinks.cross] at a
    exact a

end LatticeLinks

#print axioms LatticeLinks.parallel_face
#print axioms LatticeLinks.vertical_face
