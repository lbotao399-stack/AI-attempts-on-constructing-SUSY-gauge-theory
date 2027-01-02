import WilsonDeficit.Return

/-! The polar part comes from the actual U01 binomial series. Its self-adjointness and square use the admitted kernel sign, with no inverse of the overlap matrix. -/
namespace XuGap.WilsonDeficit
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU2GWAlgebra
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (hn : 3 ≤ n) (even : Even n)
local notation "D" => overlap U
local notation "H" => wilsonH U
local notation "X" => wilsonX U
local notation "J" => polarity (wilsonH U)
local notation "N" => Fintype.card (Slot n)
local notation "P" => polarity (wilsonH U) * wilsonH U
local notation "Y" => chir * polarity (wilsonH U) - 1

theorem commutation : Commute H J := by
  have s : Commute H (slack H) :=
    (Commute.one_right _).sub_right (((Commute.refl H).pow_right 2).smul_right _)
  exact ((Commute.refl H).smul_right _).mul_right
    (Commute.tsum_right _ fun i => (s.pow_right i).smul_right _)

include g

theorem self : star P = P := by
  rw [star_mul,actual_polarity_star β U g]
  have a : star H = H := (actualWilsonFrame U).H_star
  rw [a,(commutation U).eq]

theorem square : P * P = star X * X := by
  rw [← mul_assoc,mul_assoc J H J,(commutation U).eq,← mul_assoc J J,
    actual_polarity_square β U g,one_mul]
  exact (actualWilsonFrame U).H_square

theorem polar : Y * P = X - P := by
  rw [sub_mul,one_mul,← mul_assoc,mul_assoc chir J J,actual_polarity_square β U g,mul_one]
  change chir*(chir*X) - P = X - P
  rw [← mul_assoc,actual_chir_sq,one_mul]

theorem remainder : Y * star Y = (4:ℝ) • (1-star D*D) := by
  have a : Y = (-2:ℂ) • (1-D) := by unfold overlap; module
  have c : (1-D)*star (1-D) = 1 - star D*D := by
    rw [← ModeProduct.complement β U g]
    simp only [star_sub,star_one,Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one,
      ← actual_overlap_normal β U g]
    abel
  rw [a,star_smul,Matrix.smul_mul,Matrix.mul_smul,c,smul_smul]
  ext i j : 1
  norm_num [Matrix.smul_apply,Complex.real_smul]

end

/-! Apply the trace comparison to the single-link actual U1 law. The one-sided bound holds also for singular massless fields. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU2GWAlgebra
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (hn : 3 ≤ n) (even : Even n)
local notation "D" => overlap U
local notation "H" => wilsonH U
local notation "X" => wilsonX U
local notation "J" => polarity (wilsonH U)
local notation "N" => Fintype.card (Slot n)
local notation "P" => polarity (wilsonH U) * wilsonH U
local notation "Y" => chir * polarity (wilsonH U) - 1

include g

theorem comparison :
    (trace (star (X-star X)*(X-star X))).re ≤
      16*49*((N:ℝ) - (trace (star D*D)).re) := by
  have l : star X * X ≤ (49:ℝ) • (1:Op n) := by
    have a (i : Slot n) : ModeProduct.spectrum X i ≤ 49 := by
      refine (le_abs_self _).trans
        ((ActualU1PolarityConvergenceU01.eigen_abs_le_norm _ (ModeProduct.hermitian X) i).trans ?_)
      rw [CStarRing.norm_star_mul_self]
      exact (mul_self_le_mul_self (norm_nonneg _) (seven (actualWilsonFrame U))).trans
        (by norm_num)
    rw [← sub_nonneg,ModeProduct.diagonalize,← PowerTrace.one (ModeProduct.frame X),
      show (49:ℝ) • PowerTrace.along (ModeProduct.frame X) (fun _ => 1) =
        (49:ℂ) • PowerTrace.along (ModeProduct.frame X) (fun _ => 1) from by
          ext i j : 1; norm_num [Matrix.smul_apply,Complex.real_smul],
      ← show ((49:ℝ):ℂ)=49 by norm_num,ModeProduct.scale,PowerTrace.sub,PowerTrace.along,
      Unitary.conjStarAlgAut_apply]
    apply star_right_conjugate_nonneg
    rw [Matrix.nonneg_iff_posSemidef,Matrix.posSemidef_diagonal_iff]
    intro i
    apply Complex.le_def.mpr
    simpa using sub_nonneg.mpr (a i)
  have b := nonneg_trace (star_right_conjugate_nonneg (sub_nonneg.mpr l) Y)
  rw [← square β U g,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,trace_sub,trace_smul,Complex.sub_re,Complex.smul_re,smul_eq_mul,
    remainder β U g,trace_smul,trace_sub,trace_one,Complex.smul_re,smul_eq_mul,
    Complex.sub_re,Complex.natCast_re] at b
  have c : (Y*P)*star (Y*P) = Y*(P*P)*star Y := by
    rw [star_mul,self β U g,← Matrix.mul_assoc,Matrix.mul_assoc Y]
  have e : X-star X = Y*P-star (Y*P) := by
    rw [polar β U g,star_sub,self β U g]
    abel
  rw [e]
  refine (skew_trace _).trans ?_
  rw [c]
  linarith only [b]

include hn in
theorem deficit : (trace (star D * D)).re ≤ (97/98)*(N:ℝ) := by
  have a := comparison β U g
  rw [wilson_skew U hn] at a
  linarith only [a]

end

end
end XuGap.WilsonDeficit
#print axioms XuGap.WilsonDeficit.commutation
#print axioms XuGap.WilsonDeficit.self
#print axioms XuGap.WilsonDeficit.square
#print axioms XuGap.WilsonDeficit.polar
#print axioms XuGap.WilsonDeficit.remainder
#print axioms XuGap.WilsonDeficit.comparison
#print axioms XuGap.WilsonDeficit.deficit
