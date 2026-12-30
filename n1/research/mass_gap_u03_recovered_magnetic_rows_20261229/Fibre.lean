import Recovered.Estimate
import XuGap.ActualNativeColorMatrix

/-! Use orthogonal spin and color coordinates before the Schur estimate. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix

def fibrePrice : ℝ := Real.sqrt 12

theorem fibre_pos : 0 < fibrePrice := Real.sqrt_pos.mpr (by norm_num)

theorem fibre_star (B : COp) : ‖star B‖ = ‖B‖ := by
  rw [ContinuousLinearMap.star_eq_adjoint,LinearIsometryEquiv.norm_map]

theorem full_row (B : COp) (i : CIndex) :
    (∑ j, ‖colorEntry B i j‖^2) ≤ ‖B‖^2 := by
  have e : colorEntry (B * star B) i i = ↑(∑ j, ‖colorEntry B i j‖^2) := by
    rw [colorEntry_mul, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [colorEntry_star,Complex.ofReal_pow]
    exact Complex.mul_conj' _
  have t := (colorEntry_norm _ i i).trans (norm_mul_le B (star B))
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),fibre_star,←sq] at t
  exact t

theorem fibre_row (B : COp) (i : CIndex) :
    (∑ j, ‖colorEntry B i j‖) ≤ fibrePrice * ‖B‖ := by
  have t := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : CIndex => (1:ℝ))
    (fun j => ‖colorEntry B i j‖)
  have c : Fintype.card CIndex = 12 := by decide
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,c,nsmul_eq_mul,mul_one] at t
  have q : (∑ j, ‖colorEntry B i j‖)^2 ≤ (fibrePrice * ‖B‖)^2 := by
    rw [mul_pow,fibrePrice,Real.sq_sqrt (by norm_num)]
    exact t.trans (mul_le_mul_of_nonneg_left (full_row B i) (by norm_num))
  exact le_of_sq_le_sq q (mul_nonneg fibre_pos.le (norm_nonneg _))

theorem fibre_col (B : COp) (j : CIndex) :
    (∑ i, ‖colorEntry B i j‖) ≤ fibrePrice * ‖B‖ := by
  simpa only [colorEntry_star,fibre_star,norm_star] using fibre_row (star B) j

abbrev PhysicalSpin := Fin 4 × Fin 3

def reflectSpin : PhysicalSpin ≃ CIndex := Equiv.prodComm _ _

theorem transported (U B V : COp) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    ‖U * B * V‖ ≤ ‖B‖ := by
  calc
    _ ≤ ‖U*B‖ * ‖V‖ := norm_mul_le _ _
    _ ≤ ‖U*B‖ := mul_le_of_le_one_right (norm_nonneg _) hV
    _ ≤ ‖U‖ * ‖B‖ := norm_mul_le _ _
    _ ≤ ‖B‖ := mul_le_of_le_one_left (norm_nonneg _) hU

#print axioms XuGap.MagneticGrid.Recovered.fibrePrice
#print axioms XuGap.MagneticGrid.Recovered.fibre_pos
#print axioms XuGap.MagneticGrid.Recovered.fibre_star
#print axioms XuGap.MagneticGrid.Recovered.full_row
#print axioms XuGap.MagneticGrid.Recovered.fibre_row
#print axioms XuGap.MagneticGrid.Recovered.fibre_col
#print axioms XuGap.MagneticGrid.Recovered.PhysicalSpin
#print axioms XuGap.MagneticGrid.Recovered.reflectSpin
#print axioms XuGap.MagneticGrid.Recovered.transported

end XuGap.MagneticGrid.Recovered
end
