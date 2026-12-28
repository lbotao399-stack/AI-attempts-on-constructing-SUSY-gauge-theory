import HaarPatch
import PairedBlock

/-!
# The matrix chord in four real coordinates

No choice of density for Haar measure is needed. The operator
chord of special unitary links is the Euclidean distance between
their first rows.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix MeasureTheory Set
open scoped Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental gaugeHaar)
open XuGap.ActualU1GaugeAdmissionU01

def rowFour (u : SU2) : Fin 4 → ℝ :=
  ![(fundamental u 0 0).re,(fundamental u 0 0).im,
    (fundamental u 0 1).re,(fundamental u 0 1).im]

theorem special_paired (u : SU2) : paired (fundamental u) :=
  ⟨congrArg (fun A : Block => A 1 0) (fundamental_form u),
    congrArg (fun A : Block => A 1 1) (fundamental_form u)⟩

theorem paired_square (A : Block) (h : paired A) :
    ‖A‖^2 = ‖A 0 0‖^2 + ‖A 0 1‖^2 := by
  have e : Aᴴ = Matrix.adjugate A := by
    rw [Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply,h.1,h.2]
  have t := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [e,adjugate_mul,paired_value h,norm_smul,norm_one,mul_one,
    Complex.norm_of_nonneg (by positivity),←pow_two] at t
  exact t.symm

theorem row_unit (u : SU2) : ∑ i, rowFour u i ^ 2 = 1 := by
  have h := paired_square _ (special_paired u)
  rw [fund_norm_one,one_pow] at h
  rw [h,Fin.sum_univ_four]
  simp [rowFour,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem row_bound (u : SU2) (i : Fin 4) : |rowFour u i| ≤ 1 := by
  have h : rowFour u i ^ 2 ≤ ∑ j, rowFour u j ^ 2 :=
    Finset.single_le_sum (f := fun j => rowFour u j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  rw [row_unit] at h
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem row_pivot (u : SU2) : ∃ j, 1/2 ≤ |rowFour u j| := by
  by_contra! h
  have e (i : Fin 4) : rowFour u i ^ 2 < 1/4 := by
    obtain ⟨a,b⟩ := abs_lt.mp (h i)
    nlinarith
  have t := row_unit u
  rw [Fin.sum_univ_four] at t
  linarith only [t,e 0,e 1,e 2,e 3]

theorem row_distance (u v : SU2) :
    ‖fundamental u - fundamental v‖^2 = ∑ i, (rowFour u i - rowFour v i)^2 := by
  rw [paired_square _ (paired_sub (special_paired u) (special_paired v)),Fin.sum_univ_four]
  simp [rowFour,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem chord_left (w u v : SU2) :
    ‖fundamental (w*u) - fundamental (w*v)‖ = ‖fundamental u - fundamental v‖ := by
  rw [fund_mul,fund_mul,←mul_sub]
  have h (x : SU2) (A : Block) : ‖fundamental x * A‖ ≤ ‖A‖ :=
    (norm_mul_le _ _).trans_eq (by rw [fund_norm_one,one_mul])
  apply le_antisymm (h w _)
  have b := h w⁻¹ (fundamental w * (fundamental u - fundamental v))
  rwa [fund_inv,←mul_assoc,fund_unitaryL,one_mul] at b

theorem linkBall_equal (u v : SU2) (r : ℝ) :
    gaugeHaar.real (linkBall u r) = gaugeHaar.real (linkBall v r) := by
  let w := v*u⁻¹
  have e : (fun x => w*x) ⁻¹' (linkBall v r) = linkBall u r := by
    ext x
    have hw : w*u = v := by simp [w]
    change ‖fundamental (w*x)-fundamental v‖ < r ↔ ‖fundamental x-fundamental u‖ < r
    rw [← hw,chord_left]
  rw [measureReal_def,measureReal_def,← e,measure_preimage_mul]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.special_paired
#print axioms XuGap.MagneticGrid.paired_square
#print axioms XuGap.MagneticGrid.row_unit
#print axioms XuGap.MagneticGrid.row_bound
#print axioms XuGap.MagneticGrid.row_pivot
#print axioms XuGap.MagneticGrid.row_distance
#print axioms XuGap.MagneticGrid.chord_left
#print axioms XuGap.MagneticGrid.linkBall_equal
