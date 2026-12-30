import LatticeDag.Charges
import SectorGap.AxisMatrix
import LatticeDag.XiTransfer

/-!
# Recover the vector action in the time-axis frame

We will only need a half turn, a cycle of the three spatial coordinates
and the central element sending a point to its negative. Both spin
matrices in the spatial rotations are in SU(2).
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open Complex Matrix LatticeDag.Charges

structure Still (A B : SL2) : Prop where
  left : A.1 ∈ unitary M2
  right : B.1 ∈ unitary M2
  fixed : A.1 * B.1ᵀ = 1

def turn (A B : SL2) (μ : Fin 4) : M2 :=
  (A⁻¹).1 * tm μ * (B⁻¹).1ᵀ

variable {T : Theory}

theorem spin (c : ChiralLabelsT T) (A B : SL2)
    (a b : Fin 2) : ∑ μ, tm μ a b • T.rot (A,B) (T.R μ) =
      ∑ μ, turn A B μ a b • T.R μ := by
  have h := c.R_vector A B a b
  unfold Theory.bi at h
  rw [map_sum] at h
  simp_rw [map_smul, Finset.smul_sum, smul_smul] at h
  rw [h]
  simp_rw [show ∀ i : Fin 2, ∑ j, ∑ μ, ((A⁻¹).1 a i * (B⁻¹).1 b j * tm μ i j) • T.R μ =
      ∑ μ, ∑ j, ((A⁻¹).1 a i * (B⁻¹).1 b j * tm μ i j) • T.R μ from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro μ _
  simp only [turn,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,
    add_smul,add_mul]
  module

theorem vec (c : ChiralLabelsT T) (A B : SL2) (Y : Fin 4 → T.L)
    (h : ∀ a b, ∑ μ, turn A B μ a b • T.R μ = T.bi Y a b) (μ : Fin 4) :
    T.rot (A,B) (T.R μ) = Y μ := by
  have z := LocalStress.components (X := fun ν => T.rot (A,B) (T.R ν) - Y ν)
    (fun a b => by simp only [smul_sub, Finset.sum_sub_distrib, spin c, h, Theory.bi, sub_self]) μ
  exact sub_eq_zero.mp z

theorem antipode (c : ChiralLabelsT T) (μ) : T.rot (-1,1) (T.R μ) = -T.R μ := by
  apply vec c (-1) 1 (fun ν => -T.R ν)
  intro a b
  simp [turn,Theory.bi]

def halfA : SL2 := ⟨!![-I,0;0,I], by simp [Matrix.det_fin_two]⟩
def halfB : SL2 := ⟨!![I,0;0,-I], by simp [Matrix.det_fin_two]⟩

theorem half_still : Still halfA halfB := by
  constructor
  · simpa only [halfA,inv_neg,inv_I,neg_neg] using LatticeDag.Xi.unitary_dg (-I) (by simp)
  · simpa only [halfB,inv_I] using LatticeDag.Xi.unitary_dg I norm_I
  · have t : halfB.1ᵀ = halfB.1 := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [t]
    change !![-I,0;0,I] * !![I,0;0,-I] = (1 : M2)
    rw [Matrix.mul_fin_two,Matrix.one_fin_two]
    simp only [zero_mul,mul_zero,add_zero,zero_add,neg_zero,neg_mul,mul_neg,I_mul_I,neg_neg]

theorem intertwine {A B : SL2} (g : Still A B) {μ : Fin 4} {Y : M2}
    (e : tm μ * A.1 = A.1 * Y) : turn A B μ = Y := by
  have r : B.1ᵀ * (B⁻¹).1ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
    simp
  have u : (B⁻¹).1ᵀ = A.1 := (left_inv_eq_right_inv g.fixed r).symm
  rw [turn,u,mul_assoc,e,← mul_assoc,← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel]
  simp

theorem half_spin (μ : Fin 4) :
    turn halfA halfB μ = ![tm 0,-tm 1,-tm 2,tm 3] μ := by
  apply intertwine half_still
  obtain ⟨a,b,c,d⟩ := box2_tm
  rw [show halfA.1 = box2 (-I) 0 0 I from rfl]
  fin_cases μ
  · change tm 0 * _ = _ * tm 0
    rw [a,box2_mul,box2_mul]
    apply box2_eq <;> simp
  · change tm 1 * _ = _ * -tm 1
    rw [b,box2_neg,box2_mul,box2_mul]
    apply box2_eq <;> simp
  · change tm 2 * _ = _ * -tm 2
    rw [c,box2_neg,box2_mul,box2_mul]
    apply box2_eq <;> simp
  · change tm 3 * _ = _ * tm 3
    rw [d]

theorem half_vec (c : ChiralLabelsT T) (μ) :
    T.rot (halfA,halfB) (T.R μ) = ![T.R 0,-T.R 1,-T.R 2,T.R 3] μ := by
  apply vec c
  intro a b
  rw [Theory.bi, Fin.sum_univ_four, Fin.sum_univ_four,
    half_spin 0, half_spin 1, half_spin 2, half_spin 3]
  change tm 0 a b • T.R 0 + (-tm 1) a b • T.R 1 + (-tm 2) a b • T.R 2 +
      tm 3 a b • T.R 3 = tm 0 a b • T.R 0 + tm 1 a b • (-T.R 1) +
      tm 2 a b • (-T.R 2) + tm 3 a b • T.R 3
  rw [Matrix.neg_apply,Matrix.neg_apply,neg_smul,neg_smul,smul_neg,smul_neg]

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.spin
#print axioms SectorGap.AxisTest.vec
#print axioms SectorGap.AxisTest.antipode
#print axioms SectorGap.AxisTest.half_still
#print axioms SectorGap.AxisTest.intertwine
#print axioms SectorGap.AxisTest.half_spin
#print axioms SectorGap.AxisTest.half_vec
