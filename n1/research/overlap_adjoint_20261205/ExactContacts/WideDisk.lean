import ExactContacts.UniformCut

/-!
# Disks with any prescribed multiples of the inverse square of the side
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

variable {ε k : ℝ}

theorem shrink (g : l.Stable β h ε) (a : 0 ≤ k) (b : k ≤ h) :
    l.Stable β k ε := by
  refine ⟨le_trans ?_ g.1,fun z u => g.2 z (u.trans (by linarith only [b]))⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a b _)
    (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (l.nn _ _))

theorem wide_disk (F : CouplingFamily) (R : ℕ → ℝ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
    ∀ᵐ x ∂volume.restrict F.I, ∀ (i : ℕ) (P : Bool), ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
      ∀ᶠ j in atTop, Physical ((F.tr x).lattice i (s j)) P ((F.tr x).β i (s j))
        (2*|R j| / ((F.tr x).size i (s j):ℝ)^2) ε := by
  obtain ⟨s,k,p⟩ := joint_cut F (fun j => |R j|)
  have w : ∀ᶠ j : ℕ in atTop, 0 ≤ 1/(j+1:ℝ) ∧ 1/(j+1:ℝ) ≤ 1/2 := by
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const
      (by norm_num : (0:ℝ) < 1/2)] with j h
    exact ⟨by positivity,h⟩
  refine ⟨s,k,?_⟩
  filter_upwards [selected_windows F k.tendsto_atTop w inverse_summable] with x t
  intro i P ε a b
  filter_upwards [t i P ε a b,eventually_ge_atTop i] with j d y
  refine physical _ _ (shrink _ d.1 (by positivity) ?_)
  rw [LatticeDag.Energy.size_common F x F.lo]
  have m : 0 < ((F.tr F.lo).size i (s j):ℝ) := by exact_mod_cast NeZero.pos _
  rw [div_le_iff₀ (by positivity)]
  linarith only [p j i y]

end TiltLaw

end ExactContacts.Curvature
