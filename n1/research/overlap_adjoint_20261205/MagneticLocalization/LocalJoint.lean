import LocalRate
import LocalDifference

/-!
# The actual four signed evaluations of a two-label recursion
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
variable {x y f g u v w : Fields n}

structure jointFlow (u N : ℕ) (r C Z : ℝ) (I : Bool → Bool → ℝ) where
  within : u ≤ N
  X : ℕ → Type
  Y : ℕ → Type
  D : ℕ → Type
  [nx : ∀ k, SeminormedAddCommGroup (X k)]
  [ny : ∀ k, SeminormedAddCommGroup (Y k)]
  [nd : ∀ k, SeminormedAddCommGroup (D k)]
  left : ∀ k, Bool → X k
  right : ∀ k, Bool → Y k
  joint : ∀ k, Bool → Bool → D k
  action : ∀ k, Bool → Bool → jointAction (X (k+1)) (Y (k+1)) (D (k+1)) (D k)
  final : jointAction (X 0) (Y 0) (D 0) ℝ
  start : ∀ i j, joint N i j = 0
  next : ∀ k, k < N → ∀ i j, joint k i j =
    (action k i j).read (joint (k+1) i j) (left (k+1) i) (right (k+1) j)
  common : ∀ k, k < u → ∀ i j, action k i j = action k false false
  linear : ∀ k, k < N → ∀ i j z, ‖(action k i j).together z‖ ≤ r^31 * ‖z‖
  product : ∀ k, k < N → ∀ i j x y, r^k * ‖(action k i j).separate x y‖ ≤ C * ‖x‖ * ‖y‖
  upper : ∀ k, u ≤ k → k ≤ N → ∀ i, ‖left k i‖ ≤ C ∧ ‖right k i‖ ≤ C
  lower : ∀ k, k ≤ u → ‖left k false - left k true‖ ≤ C*(r^24)^(u-k) ∧
    ‖right k false - right k true‖ ≤ C*(r^24)^(u-k)
  identify : ∀ i j, I i j = final.read (joint 0 i j) (left 0 i) (right 0 j)
  read_joint : ∀ z, ‖final.together z‖ ≤ Z * C * ‖z‖
  read_singles : ∀ x y, ‖final.separate x y‖ ≤ Z * C * (‖x‖ * ‖y‖)

attribute [local instance] jointFlow.nx jointFlow.ny jointFlow.nd
variable {u N : ℕ} {r C Z : ℝ} {I : Bool → Bool → ℝ}

theorem signedSquare (r : ℝ) (k : ℕ) : ((r^24)^k)^2 = (r^48)^k := by
  rw [←pow_mul,mul_comm k,pow_mul,←pow_mul r 24 2]

theorem jointFlow.above (a : jointFlow u N r C Z I) (p : 0 < r) (q : r < 1) (c : 0 ≤ C)
    (i j : Bool) : r^u * ‖a.joint u i j‖ ≤ highCost r C := by
  refine joint_high p q c (fun k => r^k * ‖a.joint k i j‖) (N:=N) (u:=u) ?_ ?_ u le_rfl a.within
  · simp only [a.start,norm_zero,mul_zero]
  · intro k e l
    dsimp only
    rw [a.next k l]
    simpa only [one_pow,mul_one] using (a.action k i j).step (k:=k) p c
      (a.linear k l i j) (a.product k l i j) (a.joint (k+1) i j) (a.left (k+1) i)
      (a.right (k+1) j) (t:=1) ((a.upper _ (by omega) l i).1.trans_eq (mul_one C).symm)
        ((a.upper _ (by omega) l j).2.trans_eq (mul_one C).symm)

theorem jointFlow.below (a : jointFlow u N r C Z I) (p : 0 < r) (q : r < 1) (c : 0 ≤ C) :
    ‖exchangeSum (a.joint 0)‖ ≤ (r^30)^u * lowCost r C := by
  have e : r^0 * ‖exchangeSum (a.joint 0)‖ ≤ (r^30)^u * lowCost r C := by
    apply joint_low p q c (fun k => r^k * ‖exchangeSum (a.joint k)‖)
    · exact exchangeSum_bound _ (by positivity) (a.above p q c)
    intro k h
    have l := h.trans_le a.within
    have eq : a.joint k = fun i j => (a.action k false false).read
        (a.joint (k+1) i j) (a.left (k+1) i) (a.right (k+1) j) := by
      funext i j
      rw [a.next k l,a.common k h]
    rw [eq,jointAction.exchange]
    have v := a.lower _ h
    have s := (a.action k false false).step p c
      (a.linear k l false false) (a.product k l false false)
      (exchangeSum (a.joint (k+1))) _ _ v.1 v.2
    rwa [signedSquare] at s
  simpa only [pow_zero,one_mul] using e

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.signedSquare
#print axioms XuGap.MagneticGrid.Centered.jointFlow.above
#print axioms XuGap.MagneticGrid.Centered.jointFlow.below

/-!
# A uniform signed estimate with the original compensated denominator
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
variable {x y f g u v w : Fields n}

attribute [local instance] jointFlow.nx jointFlow.ny jointFlow.nd
variable {u N : ℕ} {r C Z : ℝ} {I : Bool → Bool → ℝ}

theorem jointFlow.decay (a : jointFlow u N r C Z I) (p : 0 < r) (q : r < 1)
    (c : 0 ≤ C) (w : 0 ≤ Z) :
    |exchangeSum I| ≤ Z * (finalCost r C * (r^30)^u) := by
  let d := exchangeSum (a.joint 0)
  let x := a.left 0 false - a.left 0 true
  let y := a.right 0 false - a.right 0 true
  have v := a.lower 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at v
  have e : ‖x‖ * ‖y‖ ≤ C^2 * (r^30)^u := by
    refine (mul_le_mul v.1 v.2 (norm_nonneg _) (by positivity)).trans ?_
    rw [←sq,mul_pow,signedSquare]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one p.le q.le (by decide)) u)
        (sq_nonneg C)
  have f : I = fun i j => a.final.read (a.joint 0 i j) (a.left 0 i) (a.right 0 j) :=
    funext fun i => funext (a.identify i)
  rw [f,jointAction.exchange,←Real.norm_eq_abs]
  have k : 0 ≤ Z*C := mul_nonneg w c
  refine (norm_add_le (a.final.together d) (a.final.separate x y)).trans ?_
  refine (add_le_add ((a.read_joint _).trans (mul_le_mul_of_nonneg_left (a.below p q c) k))
    ((a.read_singles _ _).trans (mul_le_mul_of_nonneg_left e k))).trans_eq ?_
  unfold finalCost
  ring

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩

variable {H : Paths b.side S.n} [MeasurableSpace H.past] {P Q : record H}

def fourReadings (a : historyLaw H) (P Q : record H) (i j : Bool) :=
  readingIntegral b a (if i then Q else P) (if j then Q else P) P

theorem historyLaw.control (a : historyLaw H) [IsFiniteMeasure a.law]
    (p : seen P) (q : seen Q) (x : boundedRecord P) (y : boundedRecord Q) (h : correct P)
    (e : jointFlow u b.N r C b.vac.compensated (fourReadings a P Q))
    (hr : 0 < r) (lr : r < 1) (hc : 0 ≤ C) (pos : 0 ≤ b.vac.compensated)
    {ε : ℝ} (small : finalCost r C * (r^30)^u ≤ ε) :
    H.integrate (observedLoss b H (matrixRows Q)) ≤ ENNReal.ofReal (b.vac.compensated*ε) := by
  rw [a.difference p q x y h]
  apply ENNReal.ofReal_le_ofReal
  have d : exchangeSum (fourReadings a P Q) = signedIntegral b a P Q := rfl
  rw [←d]
  exact (le_abs_self _).trans ((e.decay hr lr hc pos).trans
    (mul_le_mul_of_nonneg_left small pos))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.jointFlow.decay
#print axioms XuGap.MagneticGrid.Centered.historyLaw.control
