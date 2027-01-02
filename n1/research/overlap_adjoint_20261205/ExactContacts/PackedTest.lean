import ExactContacts.ProbeMean
import ExactContacts.BlockTranslation

/-!
# A volume-exponential test of small values on disjoint translates
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {F : Config n → ℂ} {L t : ℝ} {K : ℕ} {s : Finset (Link n)} {T : Finset (Site n)}

def reads (T : Finset (Site n)) (F : Config n → ℂ) (t : ℝ) (U : Config n) : ℝ :=
  ∑ x : T, damp t (F ((shift x.val).cfg U))

def packed (T : Finset (Site n)) (F : Config n → ℂ) (L t : ℝ) (U : Config n) : ℝ :=
  Real.exp (L * reads T F t U)

theorem packed_prod (U : Config n) : packed T F L t U =
    ∏ x : T, probe L t (F ((shift x.val).cfg U)) := by
  rw [packed,reads,Finset.mul_sum,Real.exp_sum]
  rfl

theorem read_continuous (a : Continuous F) (t : ℝ) (T : Finset (Site n)) :
    Continuous (reads T F t) := by
  refine continuous_finset_sum _ fun x _ => ?_
  have h : Continuous (shift (x:Site n)).cfg := continuous_pi fun _ => continuous_apply _
  exact (continuous_const.mul (a.comp h).norm).neg.rexp

theorem packed_continuous (a : Continuous F) (L t : ℝ) (T : Finset (Site n)) :
    Continuous (packed T F L t) := (continuous_const.mul (read_continuous a _ _)).rexp

def SampleBound (s : Finset (Link n)) (F : Config n → ℂ) (L t R : ℝ) (J : ℕ) :=
  ∀ U : Config n, avg (fun i : Choices n J => probe L t (F (randomize R U U s i))) ≤ 2

set_option maxHeartbeats 500000 in
theorem packed_avg (b : Supported s F) (w : Apart s T)
    (a₀ : SampleBound s F L t R J) (U : Config n) :
    avg (fun z : T → Choices n J =>
        packed T F L t (multiplier s R z * U)) ≤ 2^T.card := by
  let f := fun (x : T) (i : Choices n J) =>
    probe L t (F (randomize R ((shift x.val).cfg U) ((shift x.val).cfg U) s i))
  have a (z : T → Choices n J) :
      packed T F L t (multiplier s R z * U) = ∏ x, f x (z x) := by
    rw [packed_prod]
    exact Finset.prod_congr rfl fun x _ => congrArg (probe L t)
      (sample_read b w R z ((shift x.val).cfg U) U x)
  simp_rw [a]
  rw [avg_prod f]
  have c (x : T) : 0 ≤ avg (f x) := avg_nonneg fun i =>
    (Real.exp_pos (L*damp _ (F (randomize R ((shift x.val).cfg U) ((shift x.val).cfg U) s i)))).le
  have u (x : T) : avg (f x) ≤ 2 := a₀ ((shift x.val).cfg U)
  refine (Finset.prod_le_prod (fun x _ => c x) (fun x _ => u x)).trans_eq ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_coe]

end ExactContacts.Fluctuation
