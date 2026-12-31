import SeaDisk.OneLeg

/-! Sum over one exterior letter times an ordered remainder. The outer charge contraction closes on the previous remainder. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : Slot n} {X Y Z : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}

def outside (n : ℕ) [NeZero n] (k : ℕ) :=
  (2:ℂ)⁻¹ • ∑ i : Slot n, letter i * oneLeg i k

def insideCut (n : ℕ) [NeZero n] (k : ℕ) :=
  (2:ℂ)⁻¹ • ∑ i : Slot n, order (leg i * leftCut (contact i) (bilinear n^k))

theorem outside_step (n : ℕ) [NeZero n] (k : ℕ) :
    Related (outside n k) (bilinear n * contracted n k + (k:ℂ) • outside n (k-1)) := by
  have t := (Related.sum fun i : Slot n => (leg_recur i k).front i).smul (2:ℂ)⁻¹
  simp only [mul_add,mul_smul_comm,Finset.sum_add_distrib,smul_add,
    ← Finset.smul_sum,← mul_assoc] at t
  rw [bilinear,smul_mul_assoc,Finset.sum_mul,outside,outside,smul_comm (k:ℂ)]
  exact t

theorem inside_step (n : ℕ) [NeZero n] (k : ℕ) :
    Related (insideCut n k) ((k:ℂ) • contracted n k) := by
  have h (i : Slot n) : Related (leg i * leftCut (contact i) (bilinear n ^ k))
      (leg i * (-(k:ℂ) • (letter i * bilinear n^(k-1)))) := by
    rw [Related,← mul_sub]
    exact Erased.rows _ (cut_related i k)
  have e := (Related.sum fun i => (h i).order).smul (2:ℂ)⁻¹
  simp only [mul_smul_comm,← mul_assoc,map_smul,← Finset.smul_sum,← map_sum,
    ← Finset.sum_mul,leg_flip] at e
  simp only [neg_mul,map_neg,neg_smul,smul_neg,neg_neg] at e
  rw [insideCut,← map_sum]
  cases k with
  | zero => simpa only [Nat.cast_zero,zero_smul,smul_zero] using e
  | succ k =>
    conv_rhs => rw [contracted,pow_succ',bilinear,smul_mul_assoc,map_smul,smul_comm _ (2:ℂ)⁻¹]
    exact e

#print axioms SeaDisk.outside
#print axioms SeaDisk.insideCut
#print axioms SeaDisk.outside_step
#print axioms SeaDisk.inside_step

end SeaDisk
end
