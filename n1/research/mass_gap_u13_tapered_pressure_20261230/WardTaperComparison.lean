import XuGap.WardTaperTransport

/-!
# A determinant comparison at full radius, with no inverse on the starting field
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.WardGram
namespace XuGap.WardTaper

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The exact cost before discarding the signed linear term. -/
def expense (Y H : Matrix I I ℂ) :=
  energy (1+Y*H) + energy Y - Fintype.card I

theorem local_det {R S L H B O O' Y : Matrix I I ℂ}
    (ho : circle O) (hl : Lᴴ=L) (hr : R=1-Sᴴ*S) (hL : IsUnit L.det)
    (hb : B * R = L) (hh : B * L = H) (hd : R*(O-O') = L*Y*B) :
    ‖(base R O').det‖ ^ 2 ≤
      Real.exp (expense Y H) * ‖(raised R L O).det‖ ^ 2 := by
  let W := (raised R L O)⁻¹ * L
  have hw : raised R L O * W = L := by
    unfold W
    rw [← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (raised_unit ho hl hr hL),Matrix.one_mul]
  let Z := L*(O*W)
  let F := (1+Y*H)*(1-Z)+Y*Z
  have hs := split (D := 1) ho hl hr (hw.trans (Matrix.mul_one _).symm)
  rw [Matrix.conjTranspose_one,Matrix.one_mul] at hs
  have he : energy F ≤ energy (1+Y*H)+energy Y := compression _ _ _ _ _ hs
  have hv : ‖F.det‖ ^ 2 ≤ Real.exp (expense Y H) :=
    (volume F).trans (Real.exp_le_exp.mpr (sub_le_sub_right he _))
  have hdet : (base R O').det = (raised R L O).det * F.det :=
    volume_transport hw hL (transport hb hh hw hd)
  rw [hdet,norm_mul,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right hv (sq_nonneg _)

theorem positive_pf {x y E : ℝ} (hy : 0 ≤ y)
    (he : (x^2)^2 ≤ Real.exp E * (y^2)^2) :
    x ≤ Real.exp (E/4) * y := by
  apply le_of_pow_le_pow_left₀ (show 4 ≠ 0 by decide) (mul_nonneg (Real.exp_pos _).le hy)
  rw [mul_pow,← Real.exp_nat_mul,show (↑(4:ℕ):ℝ)*(E/4)=E by norm_num; ring,
    show (4:ℕ)=2*2 by decide, pow_mul, pow_mul y]
  exact he

#print axioms XuGap.WardTaper.expense
#print axioms XuGap.WardTaper.local_det
#print axioms XuGap.WardTaper.positive_pf

end XuGap.WardTaper
