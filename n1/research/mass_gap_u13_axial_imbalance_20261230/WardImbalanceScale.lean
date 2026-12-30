import XuGap.WardImbalanceEqual

/-!
# A fixed floor at a larger probe replaces a rate at the physical mass
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

theorem probe_exponent {A B D L : ℝ} (hc : phaseBound r m A B D)
    (hL : Real.exp (-L) ≤ signal r m ^ 2) :
    4*(A+B) ≤ L+2*D := by
  have h := Real.exp_le_exp.mp (le_trans hL hc)
  linarith only [h]

variable (hm : 0 < m)
include hm

theorem two_mass_exp {M A B u E D L : ℝ} (hu : 0 ≤ u)
    (hr : realBounds r m A B u E)
    (hc : phaseBound r M A B D) (hL : Real.exp (-L) ≤ signal r M ^ 2) :
    1 + goldStep^2 * moment r m / 8 ≤ Real.exp (u*(L+2*D)+4*E) := by
  refine (quartet_lower r m hm goldStep).trans ((quartet_exp r m hm hr).trans ?_)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (probe_exponent r M hc hL) hu]

theorem two_mass {M A B u E D L : ℝ} (hu : 0 ≤ u)
    (hr : realBounds r m A B u E)
    (hc : phaseBound r M A B D) (hL : Real.exp (-L) ≤ signal r M ^ 2)
    (h₀ : 0 ≤ u*(L+2*D)+4*E) (h₁ : u*(L+2*D)+4*E ≤ 1/2) :
    goldStep^2 * moment r m ≤ 16*(u*(L+2*D)+4*E) := by
  linarith only [two_mass_exp r m hm hu hr hc hL,exp_small h₀ h₁]

#print axioms XuGap.WardImbalance.probe_exponent
#print axioms XuGap.WardImbalance.two_mass_exp
#print axioms XuGap.WardImbalance.two_mass

end XuGap.WardImbalance
