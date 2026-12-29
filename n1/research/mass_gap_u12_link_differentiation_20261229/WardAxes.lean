import XuGap.WardRotor
import XuGap.WardLinkRotation

/-!
# One prescribed fundamental link and one prescribed color
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.Measured

def colorCurve (a : Fin 3) (t : ℝ) : SU2 :=
  ⟨⟨rotor a t,rotor_unitary a t⟩,rotor_det a t⟩

theorem color_zero (a : Fin 3) : colorCurve a 0 = 1 :=
  XuGap.ActualSU2HaarU01.mat_injective (rotor_zero a)

theorem color_add (a : Fin 3) (s t : ℝ) :
    colorCurve a (s+t) = colorCurve a s * colorCurve a t :=
  XuGap.ActualSU2HaarU01.mat_injective (rotor_group a s t)

theorem color_path (a : Fin 3) : Continuous (colorCurve a) :=
  ((rotor_path a).subtype_mk (fun t => rotor_unitary a t)).subtype_mk
    (fun t => rotor_det a t)

variable {n : ℕ} (l : Link n) (a : Fin 3)

def singleCurve (t : ℝ) : Config n :=
  fun k => if k = l then colorCurve a t else 1

theorem single_zero : singleCurve l a 0 = 1 := by
  funext k
  simp only [singleCurve,color_zero,ite_self,Pi.one_apply]

theorem single_add (s t : ℝ) :
    singleCurve l a (s+t) = singleCurve l a s * singleCurve l a t := by
  funext k
  simp only [singleCurve,Pi.mul_apply]
  split
  · exact color_add a s t
  · exact (one_mul (1:SU2)).symm

theorem single_path : Continuous (singleCurve l a) := by
  apply continuous_pi
  intro k
  by_cases h : k = l
  · simp only [singleCurve,if_pos h]
    exact color_path a
  · simp only [singleCurve,if_neg h]
    exact continuous_const

theorem single_tangent (k : Link n) :
    HasDerivAt (fun t => fundamental (singleCurve l a t k))
      (if k = l then colorBasis a else 0) 0 := by
  by_cases h : k = l
  · simp only [singleCurve,if_pos h]
    exact rotor_tangent a
  · simp only [singleCurve,if_neg h]
    exact hasDerivAt_const _ _

def colorRotation : LinkRotation n where
  g := singleCurve l a
  zero := single_zero l a
  shift := single_add l a
  path := single_path l a
  generator := fun k => if k = l then colorBasis a else 0
  tangent := single_tangent l a

theorem color_nontrivial : (colorRotation l a).generator l ≠ 0 := by
  change (if l = l then colorBasis a else 0) ≠ 0
  rw [if_pos rfl]
  intro h
  have he := color_det a
  rw [h] at he
  simp only [Matrix.det_fin_two,Matrix.zero_apply,zero_mul,sub_zero] at he
  exact zero_ne_one he

#print axioms XuGap.Measured.colorCurve
#print axioms XuGap.Measured.color_zero
#print axioms XuGap.Measured.color_add
#print axioms XuGap.Measured.color_path
#print axioms XuGap.Measured.singleCurve
#print axioms XuGap.Measured.single_zero
#print axioms XuGap.Measured.single_add
#print axioms XuGap.Measured.single_path
#print axioms XuGap.Measured.single_tangent
#print axioms XuGap.Measured.colorRotation
#print axioms XuGap.Measured.color_nontrivial

end XuGap.Measured
