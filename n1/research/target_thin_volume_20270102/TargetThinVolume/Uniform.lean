import TargetThinVolume.Scale

/-! The thin exponent works with any prescribed factor at least one. The eventual starting index comes before the period, the board size, the vacuum, the numerator and the choice of expansion. -/

namespace TargetThinVolume
noncomputable section
open TargetThinQuotient TargetReconstruction.Cells TargetReconstruction.Cells.Board
open Filter Topology
variable {k m : ℕ} {w A D r U b : ℝ} {X M : ℕ → ℝ}
theorem uniform (g : growth X M) (h : k ≤ 4) (a : 0 ≤ A) (d : 0 < D) (s : 0 < r)
    (u : 0 ≤ U) :
    ∀ᶠ q in atTop, ∀ (H : ℕ) [NeZero H] (Z v : ℂ) (P : ℝ), 1 ≤ P →
      series (Cell H) k m w (slow A (X q))⁻¹ r (M q / D) U b Z v →
        repeated H (price (M q) w P) Z v := by
  filter_upwards [at_scale (m := m) (w := w) (U := U) (b := b) g h a d s,
    (growth_large g).eventually (eventually_ge_atTop D)] with q y e
  intro H inst Z v P jp hseq
  have f : 0 < M q := d.trans_le e
  have t : 0 < slow A (X q) := Real.exp_pos _
  exact ⟨k,m,w,_,r,_,U,b,inv_pos.mpr t,s,y.1,u,hseq,
    y.2.trans (le_mul_of_one_le_left (Real.rpow_pos_of_pos f _).le jp)⟩

end
end TargetThinVolume

#print axioms TargetThinVolume.uniform
