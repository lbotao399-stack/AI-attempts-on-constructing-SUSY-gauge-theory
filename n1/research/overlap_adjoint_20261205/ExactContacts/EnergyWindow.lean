import ExactContacts.Displacement

/-!
# Any prescribed sequence of multiples of the reciprocal site count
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

variable {ε : ℝ}

theorem contains_step (n : ℕ) [NeZero n] {R : ℝ} (v : 1 ≤ R)
    (j : R ≤ (n:ℝ)^2*(h/2)) : R/(n:ℝ)^4 ≤ min (h/2) (h^2) := by
  have p : 1 ≤ (n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast NeZero.one_le)
  have d : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos _
  have k : 0 < h/2 := pos_of_mul_pos_right (lt_of_lt_of_le (zero_lt_one.trans_le v) j)
    (sq_nonneg _)
  refine le_min ?_ ?_ <;> rw [div_le_iff₀ (by positivity)]
  · have w := mul_le_mul_of_nonneg_right (le_self_pow₀ p (by decide : (2:ℕ) ≠ 0)) k.le
    linarith only [j,w]
  have a := le_self_pow₀ v (by decide : (2:ℕ) ≠ 0)
  have b := pow_le_pow_left₀ (zero_le_one.trans v) j 2
  exact a.trans (b.trans (by nlinarith only [sq_nonneg (h*(n:ℝ)^2)]))

theorem inverse_late : ∀ᶠ j : ℕ in atTop, 0 ≤ 1/(j+1:ℝ) ∧ 1/(j+1:ℝ) ≤ 1/2 := by
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const
    (by norm_num : (0:ℝ) < 1/2)] with j h
  exact ⟨by positivity,h⟩

theorem energy_window (F : CouplingFamily) (R : ℕ → ℝ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ᵐ x ∂volume.restrict F.I, ∀ (i : ℕ) (ε : ℝ), 0 < ε →
        ∀ᶠ j in atTop, region ((F.tr x).size i (s j)) ((F.tr x).β i (s j))
          (|R j| / ((F.tr x).size i (s j):ℝ)^4) ε := by
  obtain ⟨s,k,y⟩ := joint_cut F (fun j => max 1 |R j|)
  refine ⟨s,k,?_⟩
  filter_upwards [control F k.tendsto_atTop inverse_late inverse_summable] with x t
  intro i ε h
  filter_upwards [t i ε h,eventually_ge_atTop i] with j e b
  refine region_shrink e ?_ le_rfl
  rw [LatticeDag.Energy.size_common F x F.lo]
  exact (div_le_div_of_nonneg_right (le_max_right 1 _) (by positivity)).trans
    (contains_step _ (le_max_left _ _) (y j i b))

end TiltLaw

end ExactContacts.Curvature
