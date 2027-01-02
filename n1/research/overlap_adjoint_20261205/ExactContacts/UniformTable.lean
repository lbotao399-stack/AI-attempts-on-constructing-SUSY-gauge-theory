import ExactContacts.LinearDepth

/-!
# One depth gives exponentially small errors on all slot words and factorial-scaled moments
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Volume

open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open SeaDisk BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeDag.BoundsSplit LatticeDag.Ordered LinkVolume
variable {tr : Trajectory} {i N j k m b : ℕ}
open XuGap.OriginalMeasure LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {g : Geometry} {β C r t : ℝ}

theorem accurate_table :
    ∃ k : ℕ, 0 < k ∧ ∀ (g : Geometry) (β : ℝ), 0 ≤ β → β ≤ (g.n:ℝ)^2 →
    ∀ l d : ℕ, k*(g.n^4+l) ≤ d →
      ‖denominator (n:=g.n) β 0‖/2 ≤ ‖SeaDisk.partition (n:=g.n) β (finiteOverlap d)‖ ∧
      (∀ w : List (Slot g.n),
        ‖readPerturbed β (finiteOverlap d) (fun _ => mon w) -
          expect β 0 (fun _ => mon w)‖ ≤ (1/2:ℝ)^(g.n^4+l)) ∧
      ∀ j, ‖finiteMoment g.n β d j - amplitude g.n β j‖ ≤
        (1/2:ℝ)^(g.n^4+l)*(j.factorial:ℝ) := by
  obtain ⟨C,p,t⟩ := uniform_near
  obtain ⟨k,a,e⟩ := depth_price
    (one_le_mul_of_one_le_of_one_le p (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 6)))
  refine ⟨k,a,fun g β h q l d b => ?_⟩
  have y := e _ _ _ (pow_pos (NeZero.pos _) 4) b
  have v := word_budget p (by positivity) y
  obtain ⟨z,w⟩ := t g β h q _ (by positivity)
    (v.trans (pow_le_one₀ (by norm_num) (by norm_num))) (finiteOverlap d)
    (fun _ u => LinkVolume.finite_bound u d) (cut_probeable _ _)
  refine ⟨z,fun W => ?_,fun j => ?_⟩
  · have u := w _ (good_const (mon W)) 1 zero_le_one
      (fun _ => by simp [weighted_mon]) (cut_summable _ _ (good_const _))
    rw [mul_one] at u
    exact u.trans v
  exact (w _ (good_const (bilinear g.n ^ j)) _ (by positivity)
    (fun _ => factorial_price g.n j) (cut_summable _ _ (good_const _))).trans
      (moment_budget j y)

end ExactContacts.Volume
