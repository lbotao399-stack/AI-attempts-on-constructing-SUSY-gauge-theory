import ExactContacts.BinomialDisc

/-!
# Continuity of the complex extension on the original finite patch
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01 XuGap.MagneticGrid
variable {n : ℕ} {U V : Config n} {z : ℂ} {δ r : ℝ}
open XuGap.ActualU1WilsonGapAlgebraU01 (WilsonFrame)
variable (W : WilsonFrame (Slot n))
variable [NeZero n]

theorem series_continuous {X : Type*} [TopologicalSpace X] (T : X → Op n) {S : Set X}
    (a : ContinuousOn T S) (b : ∀ x ∈ S, ‖slack (T x)‖ ≤ 2047/2048) :
    ContinuousOn (fun x => polarity (T x)) S := by
  have q : ContinuousOn (fun x => slack (T x)) S :=
    continuousOn_const.sub (continuousOn_const.smul (a.pow 2))
  have e := continuousOn_tsum
    (f:=fun k x => (signCoeff k : ℂ) • (slack (T x))^k)
    (fun k => continuousOn_const.smul (q.pow k)) majorant
    (fun k x h => single_term (b x h) k)
  exact (continuousOn_const.smul a).mul e

def dirac (U : Config n) (z : ℂ) :=
  (1/2:ℂ) • (1 + W.chir * polarity (hamiltonian W U z))

variable (p : Usable r) (e : ‖slack W.H‖ ≤ 1023/1024)
include p e

theorem dirac_norm (a : U ∈ patch 1 r) (h : ‖z‖ < 2) :
    ‖dirac W U z‖ ≤ 897 := by
  have b := polarity_bound (slack_safe W p a h e) (h_norm W p a h)
  rw [dirac,norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le_of_le
    (show ‖(1:Op n)‖ ≤ 1 by rw [norm_one]) (norm_mul_le_of_le (frame_chir W).le b))
    (norm_nonneg _)).trans ?_
  norm_num

theorem dirac_diff (a : U ∈ patch 1 r) (h : ‖z‖ < 2) :
    DifferentiableAt ℂ (dirac W U) z := by
  have d := series_diff (hamiltonian W U)
    (fun _ i => path_analytic W (p.nonzero a i)) (fun _ i => slack_safe W p a i e) h
  exact (differentiableAt_const _).smul ((differentiableAt_const _).add
    ((differentiableAt_const _).mul d))

theorem dirac_continuous (h : ‖z‖ < 2) :
    ContinuousOn (fun U => dirac W U z) (patch 1 r) := by
  have d := series_continuous (fun A => hamiltonian W A z)
    (S:=patch 1 r) (fun _ a => (path_continuous W (p.nonzero a h)).continuousWithinAt)
    (fun _ a => slack_safe W p a h e)
  exact continuousOn_const.smul (continuousOn_const.add (continuousOn_const.mul d))

end ExactContacts.Radial
