import ExactContacts.PackUnfold

/-!
# The logarithmic loss tested at all sites with arbitrary position-dependent coefficients
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Curvature

def fraction (d m : ℕ) :=
  severity d / ((((capacity m + capacity (8*m+1)):ℕ):ℝ)^2+1)

theorem fraction_pos (d m : ℕ) : 0 < fraction d m :=
  div_pos (severity_pos _) (by positivity)

def losses (F : Site n → Config n → ℂ) (r η : ℝ) (U : Config n) :=
  ∑ x, shortfall r η (F x ((shift x).cfg U))

theorem losses_nonneg (F : Site n → Config n → ℂ) (r η : ℝ) (U : Config n) :
    0 ≤ losses F r η U := Finset.sum_nonneg fun _ _ => shortfall_nonneg _ _ _

theorem losses_cont {F : Site n → Config n → ℂ} (h : ∀ x, Continuous (F x))
    (r : ℝ) {η : ℝ} (t : 0 < η) : Continuous (losses F r η) :=
  patch_cont (G:=fun x U => shortfall r η (F x U)) (fun i => (shortfall_cont r t).comp (h i)) _

theorem losses_exp (P : Bool) (x : Site n) (m d : ℕ) (F : Site n → Config n → ℂ)
    (r η : ℝ) (p : 1 ≤ β) (k : β ≤ (n:ℝ)^2)
    {T : Finset (Site n)} (c : n^4 ≤ T.card*((capacity m+capacity (8*m+1))^2+1))
    (U : Config n) :
    Real.exp (fraction d m * losses F r η (periodic P U)) ≤
      Real.exp ((n:ℝ)^4 + β/2 * deficit P U) *
        avg (fun y => Real.exp (patchSum (fun z =>
          charged d r η (debit (8*m)) (F z) (penalty β (origin x m) (8*m)))
            (slidePack T y) (periodic P U))) := by
  let V := periodic P U
  let g := fun z => severity d * shortfall r η (F z ((shift z).cfg V))
  let h := fun z => debit (8*m) * penalty β (origin x m) (8*m) ((shift z).cfg V)
  have b := packing_exp g h c (fun _ => mul_nonneg (severity_pos _).le
    (shortfall_nonneg _ _ _)) (fun _ => mul_nonneg (debit_pos _).le
      (penalty_nonneg (zero_le_one.trans p) _ _ _))
  have e : (∑ z, g z) = severity d * losses F r η V := (Finset.mul_sum _ _ _).symm
  rw [e,←div_mul_eq_mul_div] at b
  exact b.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (penalty_total P (origin x m) (8*m) p k U))
    (avg_nonneg fun _ => (Real.exp_pos _).le))

end ExactContacts.Fluctuation
