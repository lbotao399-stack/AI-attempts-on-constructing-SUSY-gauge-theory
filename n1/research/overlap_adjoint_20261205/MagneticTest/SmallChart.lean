import SharedFamily

/-!
# Smooth periodic probes supported in a single arbitrarily short lifted box
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory Real
open scoped ContDiff
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} {K : ℕ} {x y : MagCoord}

def cellBump (ρ : ℝ) (x y : MagCoord) :=
  ∏ i : Fin 4, smoothTransition (cos ((y i - x i)*(2*π)) - cos (ρ*(2*π)))

def shiftedPoint (y : MagCoord) (z : Fin 4 → ℤ) : MagCoord := fun i => y i + (z i:ℝ)

def isPeriodic (f : MagCoord → ℝ) := ∀ y z, f (shiftedPoint y z) = f y

theorem cell_smooth (ρ : ℝ) (x : MagCoord) : ContDiff ℝ ∞ (cellBump ρ x) := by
  exact contDiff_prod fun i _ => smoothTransition.contDiff.comp
    ((Real.contDiff_cos.comp (((contDiff_apply ℝ ℝ i).sub contDiff_const).mul
      contDiff_const)).sub contDiff_const)

theorem cell_periodic (ρ : ℝ) (x : MagCoord) : isPeriodic (cellBump ρ x) := by
  intro y z
  refine prod_congr rfl fun i _ => ?_
  rw [shiftedPoint,show (y i + ↑(z i)-x i)*(2*π) =
    (y i-x i)*(2*π) + ↑(z i)*(2*π) by ring,cos_add_int_mul_two_pi]

theorem cell_weight (ρ : ℝ) (x y : MagCoord) :
    0 ≤ cellBump ρ x y := prod_nonneg fun _ _ => smoothTransition.nonneg _

theorem cell_center (p : 0 < ρ) (r : ρ < 1/2) (x : MagCoord) : 0 < cellBump ρ x x := by
  have q := strictAntiOn_cos (Set.left_mem_Icc.mpr pi_pos.le)
    (show ρ*(2*π) ∈ Set.Icc 0 π from ⟨by positivity,by nlinarith [pi_pos]⟩) (by positivity)
  refine prod_pos fun i _ => smoothTransition.pos_of_pos ?_
  rw [sub_self,zero_mul]
  exact sub_pos.mpr q

theorem reduced_cos {s : ℝ} (p : 0 < ρ) (r : ρ < 1/2)
    (h : cos (ρ*(2*π)) ≤ cos (s*(2*π))) :
    ∃ k : ℤ, |s-(k:ℝ)| ≤ ρ := by
  let k := ⌊s+1/2⌋
  have a : |s-(k:ℝ)| ≤ 1/2 := by
    rw [abs_le]
    have b : (k:ℝ) ≤ s+1/2 := Int.floor_le _
    have c : s+1/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
    constructor <;> linarith
  have e : cos (|s-(k:ℝ)| *(2*π)) = cos (s*(2*π)) := by
    rw [←show |(s-(k:ℝ))*(2*π)| = |s-(k:ℝ)| *(2*π) by rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)],cos_abs,sub_mul,cos_sub_int_mul_two_pi]
  refine ⟨k,?_⟩
  by_contra! d
  have b := strictAntiOn_cos
    (show ρ*(2*π) ∈ Set.Icc 0 π from ⟨by positivity,by nlinarith [pi_pos]⟩)
    (show |s-(k:ℝ)| *(2*π) ∈ Set.Icc 0 π from ⟨by positivity,by nlinarith [pi_pos]⟩)
    (mul_lt_mul_of_pos_right d (by positivity))
  rw [e] at b
  exact not_le_of_gt b h

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.cell_smooth
#print axioms XuGap.MagneticGrid.cell_periodic
#print axioms XuGap.MagneticGrid.cell_weight
#print axioms XuGap.MagneticGrid.cell_center
#print axioms XuGap.MagneticGrid.reduced_cos
