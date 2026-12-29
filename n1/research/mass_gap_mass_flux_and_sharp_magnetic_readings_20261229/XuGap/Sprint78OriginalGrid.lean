import XuGap.Sprint78BandBounds

/-!
# A common finite delay on the original magnetic grids

Keep the uncompressed estimates. Neither their delay nor their contents
are inferred by unpacking the conclusion of response_delay.
-/
noncomputable section
namespace XuGap.Sprint78
open scoped InnerProductSpace ComplexConjugate
open Submodule Module XuGap.Sprint26 XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Op Config)
variable {n K : ℕ} {U : Config n} {B ε t : ℝ}

variable [NeZero n]

def pairDelay (s : Selection) (B : ℝ) : ℕ :=
  max (common_gram preferred_gram).choose
    (response_error (2*B+s.D) s.ε s.shift.1).choose

theorem both_readings (s : Selection) (d : Band U B)
    (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (late : pairDelay s B ≤ n) (i : Fin 2) :
    11/12 ≤ ‖reader n i‖^2 ∧
    (n:ℝ)*‖bandDirac d.F (initial n i) - signal n s.ε • sample n (neutralResponse i)‖ ≤ s.ε/32 := by
  obtain ⟨g,e⟩ := max_le_iff.mp late
  obtain ⟨r,_,small,gram⟩ := (common_gram preferred_gram).choose_spec n g
  have hc : Fintype.card Preferred = 6 := by simp [Preferred,Residue]
  rw [hc] at small
  norm_num at small
  exact ⟨by linarith only [reader_weight n i gram,small],
    (response_error (2*B+s.D) s.ε s.shift.1).choose_spec n e d.F d.width
      (band_moved d s.hD.le s.words q) i⟩

/-- The certified coefficient is strictly larger than 0.63. -/
theorem original_band (s : Selection) (g : ready s B n K) (d : Band U B)
    (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (late : pairDelay s B ≤ n) :
    bandBounds d.F ((1+s.D*s.C)*s.ε) (coefficient*s.ε/n) := by
  obtain ⟨h,e⟩ := both_readings s d q late 0
  have he := s.shift.1
  have r : 0 < ‖reader n 0‖ := by nlinarith [norm_nonneg (reader n 0)]
  obtain ⟨lo,hi⟩ := coefficient_range
  refine band_from_weight s g d q 0 r e (by linarith) (by linarith) ?_ ?_
  · linarith only [mul_lt_mul_of_pos_right hi he, s.shift.2.1]
  · unfold coefficient
    linarith only [mul_le_mul_of_nonneg_right (frozen_weight h r.le) he.le]

theorem three_fifths (s : Selection) (g : ready s B n K) (d : Band U B)
    (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (late : pairDelay s B ≤ n) :
    (∀ w ∈ (physicalPlus n)ᗮ, 3*s.ε/(5*(n:ℝ))*‖w‖ ≤ ‖w - onFields d.F w‖) ∧
    (∀ x ∈ (missing d.F)ᗮ, 3*s.ε/(5*(n:ℝ))*‖x‖ ≤ ‖bandDirac d.F x‖) := by
  obtain ⟨opp,full,_⟩ := original_band s g d q late
  have c : 3*s.ε/(5*(n:ℝ)) ≤ coefficient*s.ε/n := by
    rw [show 3*s.ε/(5*(n:ℝ)) = (3/5*s.ε)/n by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [coefficient_range.1]) s.shift.1.le)
      (Nat.cast_nonneg n)
  exact ⟨fun w hw => (mul_le_mul_of_nonneg_right c (norm_nonneg w)).trans (opp w hw),
    fun x hx => (mul_le_mul_of_nonneg_right c (norm_nonneg x)).trans (full x hx)⟩

/-- Uniform in the outer index, with the original probe frequency. -/
theorem original_grid_tail (s : Selection) (B : ℝ) (j : ℕ) (hj : s.J ≤ ((3^j:ℕ):ℝ)) :
    ∃ L : ℕ, ∀ (i l : ℕ), L ≤ l →
      let m : ℕ := 32*3^i*3^l
      ready s B m (3^j) ∧ pairDelay s B ≤ m := by
  obtain ⟨L,h⟩ := original_sizes s B j hj
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (pairDelay s B) (by decide : 1 < (3:ℕ))
  refine ⟨max L a, ?_⟩
  intro i l hl
  obtain ⟨u,v⟩ := max_le_iff.mp hl
  have p : 3^a ≤ (3:ℕ)^l := Nat.pow_le_pow_right (by decide) v
  exact ⟨h i l u, ha.le.trans (p.trans (Nat.le_mul_of_pos_left _ (by positivity)))⟩

end XuGap.Sprint78
end

#print axioms XuGap.Sprint78.pairDelay
#print axioms XuGap.Sprint78.both_readings
#print axioms XuGap.Sprint78.original_band
#print axioms XuGap.Sprint78.three_fifths
#print axioms XuGap.Sprint78.original_grid_tail
