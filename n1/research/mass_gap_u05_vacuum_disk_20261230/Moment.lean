import SeaDisk.Prefix
import ThermalWords.Monomial
import SeaDisk.Coefficients

/-! Each coefficient is a massless Berezin moment of the unsmeared integrated bilinear. No self-contraction has been removed. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory Polynomial
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t : ℝ}
variable {z : ℂ} {k d j r : ℕ} {A B : Op n}
open Finset
variable {f : Rows (slotCount n) k}

def bilinear (n : ℕ) : Obs n := (2:ℂ)⁻¹ • ∑ i : Slot n, rawPair i

theorem prefix_step (U : Config n) (f : Rows (slotCount n) k) (j : ℕ) :
    berezin U 0 (rowProduct n f * bilinear n ^ (j+1)) =
      (2:ℂ)⁻¹ * ∑ x, berezin U 0
        (rowProduct n (push f (orderedMatrix charge) x) * bilinear n ^ j) := by
  rw [pow_succ',← mul_assoc]
  have a : bilinear n = (2:ℂ)⁻¹ • ∑ i, rawPair ((slotOrder n).symm i) := by
    rw [bilinear,← Equiv.sum_comp (slotOrder n).symm]
  rw [a]
  simp only [mul_smul_comm,smul_mul_assoc,mul_sum,sum_mul,map_smul,map_sum,smul_eq_mul,
    append_charge,a]

def series (U : Config n) (r : ℕ) (f : Rows (slotCount n) k) := by
  letI : NeZero (slotCount n) := ⟨slots_ne n⟩
  exact rowLine (orderedMatrix (majoranaMatrix U 0)) (orderedMatrix charge) r f

theorem moment (U : Config n) (h : k+2*r = slotCount n)
    (f : Rows (slotCount n) k) (e : j ≤ r) :
    (series U r f).coeff j * (j.factorial:ℂ) =
      berezin U 0 (rowProduct n f * bilinear n ^ j) := by
  letI : NeZero (slotCount n) := ⟨slots_ne n⟩
  induction j generalizing r k with
  | zero =>
    rw [series,zeroth h,pow_zero,mul_one,product_value,Nat.factorial_zero,Nat.cast_one,mul_one]
  | succ j ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [series,coeff_step h,prefix_step]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      exact ih (k:=k+2) (r:=r) (by omega) (push f (orderedMatrix charge) x) (by omega)

#print axioms SeaDisk.bilinear
#print axioms SeaDisk.prefix_step
#print axioms SeaDisk.series
#print axioms SeaDisk.moment

end SeaDisk
end
