import ExactContacts.ShiftTests

/-!
# A single complex coupling disk that preserves all three real tests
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

theorem complex_tests :
    ∃ c : ℝ, 0 < c ∧ ∀ {Q : Programme} (X : Auxiliary Q) (z : ℕ → ℕ → ℂ),
      (∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖z i N‖ * (X.size N:ℝ)^4 ≤ c*Q.tr.β i N) →
        PhysicalTests X (fun i N f g => (magneticPair X i N f g (Q.tr.β i N+z i N)).re) := by
  obtain ⟨c,p,s⟩ := magnetic_disk (by norm_num : (0:ℝ) < 1/8) (by norm_num)
  refine ⟨c,p,?_⟩
  intro Q X z m
  apply comparable_tests
  intro f g v
  filter_upwards [m,Q.tr.side_lim.eventually_ge_atTop (2*X.d)] with i w d
  by_cases u : f = 0 ∨ g = 0
  · refine .of_forall fun N => ?_
    dsimp only
    rw [←original_source v d,magnetic_zero u,magnetic_zero u]
    simp
  push_neg at u
  filter_upwards [w,s v u.1 u.2 i d] with N r h
  have y := (Complex.abs_re_le_norm _).trans (h.2.2 (z i N) r).2.2
  have b := h.2.1
  have e : X.pair i N f g = ((X.pair i N f g).re:ℂ) := by
    rw [pair_value N (aligned_pair X d) v,Complex.ofReal_re]
  rw [Complex.sub_re,e,Complex.div_ofReal_re,Complex.one_re,abs_le] at y
  rw [norm_re (pair_nonnegative N (aligned_pair X d) v)]
  obtain ⟨a,k⟩ := y
  constructor
  · linarith only [(le_div_iff₀ b).mp (le_sub_iff_add_le.mp a)]
  linarith only [b,(div_le_iff₀ b).mp (sub_le_iff_le_add.mp k)]

end TiltLaw

end ExactContacts.Curvature
