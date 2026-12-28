import XuGap.RaisedPfaffian

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Reinstating the mass on each physical zero mode
-/

variable {I : Type} [Fintype I] [DecidableEq I] {P B : Matrix I I ℂ}

theorem dilate_corner (e : P*P = P) (l : P*B = P) (r : B*P = P) (t : ℂ) :
    dilation P t * B * dilation P t = B + (t*t-1) • P := by
  simp only [dilation,add_mul,mul_add,one_mul,mul_one,Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm,l,r,e,smul_smul]
  module

variable {n : ℕ} [NeZero n] {U : Config n} {K : Op n}

theorem ZeroProjection.transposed_dilation (p : ZeroProjection (hermD U) K)
    (β : ℝ) (ha : gaugeDensity β U ≠ 0) (t : ℂ) :
    (dilation K t)ᵀ * charge = charge * dilation K t := by
  rw [dilation,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_smul,add_mul,
    mul_add,one_mul,mul_one,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,p.charge_sym β ha]

theorem ZeroProjection.reinstate (p : ZeroProjection (hermD U) K)
    (β : ℝ) (ha : gaugeDensity β U ≠ 0) {m : ℝ} {t : ℂ} (h : t*t = m) :
    (dilation K t)ᵀ * (charge * raised U K m) * dilation K t = majoranaMatrix U m := by
  rw [← mul_assoc,p.transposed_dilation β ha,mul_assoc,mul_assoc,← mul_assoc (dilation K t),
    dilate_corner p.idempotent (p.raised_left (actual_axial U β ha) m) (p.raised_right m),
    h,raised,majoranaMatrix]
  congr 1
  module

theorem ZeroProjection.vacuum_dilation (p : ZeroProjection (hermD U) K)
    (β : ℝ) (ha : gaugeDensity β U ≠ 0) {k : ℕ} (hk : K.trace = (k:ℂ))
    {m : ℝ} {t : ℂ} (h : t*t = m) (ht : t ≠ 0) :
    vacuum U m = t^k * residual U K m := by
  have c := vacuum_congruence _ (dilation K t) (p.skew_raised β ha m)
  rw [p.reinstate β ha h,p.determinant (actual_axial U β ha).herm hk t ht,mul_comm] at c
  exact c

#print axioms XuGap.OriginalMeasure.dilate_corner
#print axioms XuGap.OriginalMeasure.ZeroProjection.transposed_dilation
#print axioms XuGap.OriginalMeasure.ZeroProjection.reinstate
#print axioms XuGap.OriginalMeasure.ZeroProjection.vacuum_dilation

end XuGap.OriginalMeasure
