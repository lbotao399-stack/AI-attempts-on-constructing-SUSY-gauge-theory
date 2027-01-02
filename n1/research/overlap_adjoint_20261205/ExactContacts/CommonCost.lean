import ExactContacts.SourceCoupling

/-!
# One half-temperature constant before choosing the programme, period or nonzero profiles
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

open scoped ComplexOrder
variable {Q : Programme} {X : Auxiliary Q} {f g : GoT.Test} {i N : ℕ}

theorem common_cost :
    ∃ C : ℝ, 1 < C ∧ ∀ {Q : Programme} {X : Auxiliary Q} {f g : GoT.Test}
      (v : Marked.Profiles X.d f g), f ≠ 0 → g ≠ 0 →
      ∀ i, 2*X.d ≤ Q.tr.side i → ∀ᶠ N in atTop,
      0 < Q.tr.β i N ∧ 0 < Marked.total X i N f g ∧
      (marked X i N f g v).warmCost (Q.tr.β i N) C ∧
      (vacuumLaw (X.lattice N) true).warmCost (Q.tr.β i N) C := by
  obtain ⟨C,a,s⟩ := marked_warm
  obtain ⟨D,b,K,j⟩ := vacuum_warm
  refine ⟨1+C+D,by linarith,?_⟩
  intro Q X f g v z w i e
  filter_upwards [s v z w i e,(size_tends X).eventually_ge_atTop K,running_ceiling X i,
    (running Q.tr i).eventually_gt_atTop 0] with N h k m p
  exact ⟨p,h.1,warm_mono _ a (by linarith only [b]) h.2,
    warm_mono _ b (by linarith only [a]) (j (X.lattice N) k _ p.le m true)⟩

theorem logarithmic_move (v : Marked.Profiles X.d f g) (d : 2*X.d ≤ Q.tr.side i)
    (a : 0 < Q.tr.β i N) (h : 0 < Marked.total X i N f g) (p : 0 < C)
    (j : (marked X i N f g v).warmCost (Q.tr.β i N) C)
    (e : (vacuumLaw (X.lattice N) true).warmCost (Q.tr.β i N) C)
    (u : -(Q.tr.β i N / 2) ≤ t) :
    Q.tr.β i N * |Real.log (magneticPair X i N f g (Q.tr.β i N+(t:ℂ))).re -
      Real.log ‖X.pair i N f g‖| ≤ 2*Real.log C*(|t| * (X.size N:ℝ)^4) := by
  rw [real_shift v h,Complex.ofReal_re,realPair_eq v h d,
    Complex.norm_of_nonneg (realPair_positive v a.le).le]
  exact warm_ratio _ _ (Marked.scale_pos X i N) a u p j e

end TiltLaw

end ExactContacts.Curvature
