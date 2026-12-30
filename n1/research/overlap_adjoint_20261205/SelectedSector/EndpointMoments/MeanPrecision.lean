import SelectedSector.PrefixCompare
import SelectedSector.EndpointEnergy

/-! Control the ratio of two finite sums without a lower bound on
the partition function. Apply the same relative error to both the
vacuum and the single insertion before taking their quotient. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

variable {n K : ℕ} {ε t T : ℝ} (p : PlaquetteLaw n)

def PlaquetteLaw.truncatedAverage (K : ℕ) (t : ℝ) :=
  p.truncated 1 K t / p.truncated 0 K t

theorem PlaquetteLaw.truncated_cap (K : ℕ) (ht : 0 ≤ t) :
    p.truncated 1 K t ≤ ((n:ℝ)^4/4800) * p.truncated 0 K t := by
  unfold truncated
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_left_comm ((n:ℝ)^4/4800)]
  exact mul_le_mul_of_nonneg_left (p.moment_cap k) (by positivity)

theorem relative_quotients {a b c d D : ℝ}
    (hb : 0 < b) (ha : 0 ≤ a) (hc : 0 ≤ c) (he : 0 ≤ ε) (hs : ε < 1)
    (ac : a ≤ D*b) (cc : c ≤ D*d)
    (al : (1-ε)*a ≤ c) (au : c ≤ a) (bl : (1-ε)*b ≤ d) (bu : d ≤ b) :
    |c/d - a/b| ≤ ε*D := by
  have hd := lt_of_lt_of_le (mul_pos (sub_pos.mpr hs) hb) bl
  have hA := (div_le_iff₀ hb).mpr ac
  have hC := (div_le_iff₀ hd).mpr cc
  have left : (1-ε)*(a/b) ≤ c/d := by
    rw [←mul_div_assoc,div_le_div_iff₀ hb hd]
    exact mul_le_mul al bu hd.le hc
  have right : (1-ε)*(c/d) ≤ a/b := by
    rw [←mul_div_assoc,div_le_div_iff₀ hd hb,mul_comm (1-ε) c,mul_assoc]
    exact mul_le_mul au bl (mul_nonneg (sub_nonneg.mpr hs.le) hb.le) ha
  rw [abs_le]
  constructor
  · linarith only [left,mul_le_mul_of_nonneg_left hA he]
  · linarith only [right,mul_le_mul_of_nonneg_left hC he]

theorem PlaquetteLaw.mean_precision (ht : 0 ≤ t) (hT : t ≤ T)
    (he : 0 ≤ ε) (hs : ε < 1) (hb : 0 < p.realTilt t)
    (cut : Real.exp (T*((n:ℝ)^4/4800)) ≤ (2:ℝ)^K * ε) :
    |p.truncatedAverage K t - p.average t| ≤ ε*((n:ℝ)^4/4800) := by
  rw [truncatedAverage,average,←p.reading_zero]
  rw [←p.reading_zero] at hb
  exact relative_quotients hb (p.reading_nonneg 1 t)
    (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (p.moment_nonneg _)) he hs
    (p.reading_cap 0 t) (p.truncated_cap K ht)
    (p.partial_relative 1 K ht hT cut) (p.partial_interval 1 K ht).1
    (p.partial_relative 0 K ht hT cut) (p.partial_interval 0 K ht).1

def meanTolerance (n N : ℕ) :=
  ((N:ℝ)+2)⁻¹ / ((n:ℝ)^4/4800+1)

theorem meanTolerance_pos (n N : ℕ) : 0 < meanTolerance n N := by
  unfold meanTolerance
  positivity

theorem meanTolerance_bounds (n N : ℕ) :
    meanTolerance n N < 1 ∧ meanTolerance n N ≤ ((N:ℝ)+2)⁻¹ ∧
      meanTolerance n N * ((n:ℝ)^4/4800) ≤ ((N:ℝ)+2)⁻¹ := by
  have l : meanTolerance n N ≤ ((N:ℝ)+2)⁻¹ :=
    div_le_self (by positivity) (le_add_of_nonneg_left (by positivity))
  have h : 1 < (N:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  refine ⟨l.trans_lt (inv_lt_one_of_one_lt₀ h),l,?_⟩
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right one_pos.le)
    (meanTolerance_pos n N).le).trans_eq (div_mul_cancel₀ _ (by positivity))

#print axioms XuGap.SelectedSector.PlaquetteLaw.truncatedAverage
#print axioms XuGap.SelectedSector.PlaquetteLaw.truncated_cap
#print axioms XuGap.SelectedSector.relative_quotients
#print axioms XuGap.SelectedSector.PlaquetteLaw.mean_precision
#print axioms XuGap.SelectedSector.meanTolerance
#print axioms XuGap.SelectedSector.meanTolerance_pos
#print axioms XuGap.SelectedSector.meanTolerance_bounds
end XuGap.SelectedSector
