import TurnPrice
import RootResponse

/-!
# Sum the factor at the preceding draw, preserving the two endpoints
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
variable {S : MagneticScales} {b : Micro S}
variable {t : PrimaryHistory} {σ : HistoryScale} {z : Schedule t σ}
variable {α B A : ℝ} {y β u w : ℕ → ℝ}

theorem nativeFactor.debit (p : 0 < A) (m : ℕ) [NeZero m] :
    -(Real.log 2/9) * (1/A) ≤ Real.log (nativeFactor m A) := by
  have v := (nativeFactor.harmonic m p).1
  have a : 1 ≤ (m:ℝ)^4 := one_le_pow₀ (by exact_mod_cast (NeZero.one_le : 1 ≤ m))
  have l : 0 ≤ tileShare m := sub_nonneg.mpr (inv_le_one_of_one_le₀ a)
  have r : tileShare m ≤ 1 := sub_le_self _ (by positivity)
  have h := mul_le_mul_of_nonneg_left (show tileShare m ^ 2 ≤ 1 by nlinarith)
    (div_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) (by positivity : (0:ℝ) ≤ 9*A))
  rw [show -(Real.log 2 / 9) * (1/A) = -(Real.log 2/(9*A)) by ring]
  linarith only [v,h]

theorem Schedule.shift_one (link : ∀ i (h : i < t.depth), (z.draw i h).y = y i)
    (i : ℕ) (p : 0 < y i) :
    -(Real.log 2/9) * (1/y i) ≤ Real.log (z.noiseFactor (i+1)) := by
  letI : NeZero σ.L := ⟨(lt_trans (by decide : 0 < 3) σ.hL).ne'⟩
  unfold noiseFactor
  split_ifs
  · rw [link,Nat.add_sub_cancel]
    exact nativeFactor.debit p _
  rw [Real.log_one]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

theorem Schedule.shift_sum (link : ∀ i (h : i < t.depth), (z.draw i h).y = y i)
    (N : ℕ) (pos : ∀ i < N, 0 < y i) :
    -(Real.log 2/9) * (∑ i ∈ range N, 1/y i) ≤
      ∑ i ∈ range N, Real.log (z.noiseFactor i) := by
  cases N with
  | zero => simp
  | succ N =>
    have v := sum_le_sum (s:=range N) fun i h =>
      z.shift_one link i (pos i (Nat.lt_succ_of_lt (mem_range.mp h)))
    rw [← Finset.mul_sum] at v
    rw [sum_range_succ,sum_range_succ' (fun i => Real.log (z.noiseFactor i)),
      show z.noiseFactor 0 = 1 by simp [noiseFactor], Real.log_one,add_zero,mul_add]
    have p := pos N (Nat.lt_succ_self N)
    apply le_trans _ v
    exact add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.nativeFactor.debit
#print axioms XuGap.MagneticGrid.Centered.Schedule.shift_one
#print axioms XuGap.MagneticGrid.Centered.Schedule.shift_sum

/-!
# Logarithmic growth in a triangular array of positive strengths
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
variable {S : MagneticScales} {b : Micro S}
variable {t : PrimaryHistory} {σ : HistoryScale} {z : Schedule t σ}
variable {α B A : ℝ} {y β u w : ℕ → ℝ}

theorem rootLog.step (i : ℕ) :
    Real.log ((↑(i+1):ℝ)+1) - Real.log ((i:ℝ)+1) ≤ 1/((i:ℝ)+1) := by
  have q : 0 < (i:ℝ)+1 := by positivity
  have p : 0 < (↑(i+1):ℝ)+1 := by positivity
  rw [← Real.log_div p.ne' q.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos p q)).trans
  push_cast
  apply le_of_eq
  field_simp

theorem rootLog.harmonic (n : ℕ) :
    Real.log ((n:ℝ)+1) ≤ ∑ i ∈ range n, 1/((i:ℝ)+1) := by
  have u := sum_le_sum (s:=range n) fun i _ => rootLog.step i
  rw [sum_range_sub (fun i : ℕ => Real.log ((i:ℝ)+1)),Nat.cast_zero,zero_add,Real.log_one,sub_zero] at u
  exact u

theorem rootLog.reverse (N : ℕ) (p : 0 < A) (v : ∀ i < N, 0 < y i)
    (s : ∀ i < N, y i ≤ A*((↑(N-1-i):ℝ)+1)) :
    Real.log ((N:ℝ)+1)/A ≤ ∑ i ∈ range N, 1/y i := by
  have h := div_le_div_of_nonneg_right (rootLog.harmonic N) p.le
  apply h.trans
  rw [← sum_range_reflect (fun i : ℕ => 1/((i:ℝ)+1)),Finset.sum_div]
  apply sum_le_sum
  intro i t
  rw [div_div]
  simpa [mul_comm] using one_div_le_one_div_of_le (v i (mem_range.mp t)) (s i (mem_range.mp t))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootLog.step
#print axioms XuGap.MagneticGrid.Centered.rootLog.harmonic
#print axioms XuGap.MagneticGrid.Centered.rootLog.reverse

/-!
# Longitudinal contribution to the exact signed sum with the actual neighboring couplings
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
variable {S : MagneticScales} {b : Micro S}
variable {t : PrimaryHistory} {σ : HistoryScale} {z : Schedule t σ}
variable {α B A : ℝ} {y β u w : ℕ → ℝ}

def Schedule.rootFit (z : Schedule t σ) (b : Micro S) (α B : ℝ) (y : ℕ → ℝ) : Prop :=
  0 < α ∧ t.depth = b.N ∧ (∀ i (h : i < t.depth), (z.draw i h).y = y i) ∧
  ∃ β u w : ℕ → ℝ,
    (∀ i < b.N, 0 < β i ∧ y i = α * β i ∧ rootCover α (u i - 2*w i)) ∧
    (∑ i ∈ range b.N, u i / β i) - (∑ i ∈ range b.N, 2*w i / β i) ≤
      (∑ l : Fin b.N, (z.wave l + Real.log (b.eigenvalue l))) + B

theorem Schedule.rootFit.positive (h : z.rootFit b α B y) (i : ℕ) (w : i < b.N) : 0 < y i := by
  obtain ⟨a,_,_,β,u,v,t,_⟩ := h
  obtain ⟨p,e,_⟩ := t i w
  exact e.symm ▸ mul_pos a p

theorem Schedule.rootFit.price (h : z.rootFit b α B y) :
    (∑ i ∈ range b.N, 1/y i) ≤ (∑ l : Fin b.N, (z.wave l + Real.log (b.eigenvalue l))) + B := by
  obtain ⟨a,_,_,β,u,v,t,g⟩ := h
  apply le_trans _ g
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i w => ?_
  obtain ⟨p,e,s⟩ := t i (mem_range.mp w)
  rw [e,← sub_div,← div_div]
  exact div_le_div_of_nonneg_right (s.bound a) p.le

theorem rootRemainder.pos : 0 < 1 - Real.log 2 / 9 := by
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem Schedule.rootFit.excess (h : z.rootFit b α B y) :
    (1-Real.log 2/9) * (∑ i ∈ range b.N, 1/y i) - B ≤ ∑ l : Fin b.N, z.noisePrice b l := by
  have v := z.shift_sum h.2.2.1 b.N h.positive
  rw [← Fin.sum_univ_eq_sum_range (fun i => Real.log (z.noiseFactor i))] at v
  simp only [noisePrice,Finset.sum_add_distrib] at *
  have e := h.price
  rw [Finset.sum_add_distrib] at e
  linarith only [e,v]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Schedule.rootFit.positive
#print axioms XuGap.MagneticGrid.Centered.Schedule.rootFit.price
#print axioms XuGap.MagneticGrid.Centered.rootRemainder.pos
#print axioms XuGap.MagneticGrid.Centered.Schedule.rootFit.excess

/-!
# Finite depth ceiling for the rotation-only calibration
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
variable {S : MagneticScales} {b : Micro S}
variable {t : PrimaryHistory} {σ : HistoryScale} {z : Schedule t σ}
variable {α B A : ℝ} {y β u w : ℕ → ℝ}
variable {K : ℝ}
theorem Schedule.rootFit.logarithmic (h : z.rootFit b α B y) (p : 0 < A)
    (cap : ∀ i < b.N, y i ≤ A*((↑(b.N-1-i):ℝ)+1)) :
    (1-Real.log 2/9)*(Real.log ((b.N:ℝ)+1)/A) - B ≤ ∑ l : Fin b.N, z.noisePrice b l := by
  have c := mul_le_mul_of_nonneg_left (rootLog.reverse b.N p h.positive cap) rootRemainder.pos.le
  linarith only [c,h.excess]

theorem Schedule.rootFit.ceiling (h : z.rootFit b α B y) (p : 0 < A)
    (cap : ∀ i < b.N, y i ≤ A*((↑(b.N-1-i):ℝ)+1))
    (r : ∑ l : Fin b.N, z.noisePrice b l ≤ K) :
    (b.N:ℝ)+1 ≤ Real.exp ((K+B)/(1-Real.log 2/9) * A) := by
  rw [← Real.log_le_iff_le_exp (by positivity),← div_le_iff₀ p,
    le_div_iff₀' rootRemainder.pos]
  linarith only [h.logarithmic p cap,r]

theorem Schedule.rootFit.excluded (h : z.rootFit b α B y) (p : 0 < A)
    (cap : ∀ i < b.N, y i ≤ A*((↑(b.N-1-i):ℝ)+1))
    (L : σ.L = b.L) (depth : Real.exp ((K+B)/(1-Real.log 2/9)*A) < (b.N:ℝ)+1) :
    ¬ calibrated b z.noiseRate K := by
  rw [z.noise_calibrated L]
  exact fun r => not_le.mpr depth (h.ceiling p cap r)

theorem rootFit.cutoff {ι : Type*} {l : Filter ι}
    {box : ι → Micro S} {K : ℝ} (deep : Tendsto (fun i => (box i).N) l atTop) (p : 0 < A) :
    ∀ᶠ i in l, ∀ (t : PrimaryHistory) (σ : HistoryScale) (z : Schedule t σ) (y : ℕ → ℝ),
      z.rootFit (box i) α B y →
      (∀ k < (box i).N, y k ≤ A*((↑((box i).N-1-k):ℝ)+1)) →
      σ.L = (box i).L → ¬ calibrated (box i) z.noiseRate K := by
  have e := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp deep).eventually
    (eventually_gt_atTop (Real.exp ((K+B)/(1-Real.log 2/9)*A)))
  filter_upwards [e] with i h
  intro t σ z y a b L
  exact a.excluded p b L (lt_trans h (lt_add_of_pos_right _ one_pos))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Schedule.rootFit.logarithmic
#print axioms XuGap.MagneticGrid.Centered.Schedule.rootFit.ceiling
#print axioms XuGap.MagneticGrid.Centered.Schedule.rootFit.excluded
#print axioms XuGap.MagneticGrid.Centered.rootFit.cutoff
