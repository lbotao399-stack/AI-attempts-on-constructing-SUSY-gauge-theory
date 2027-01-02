import GoldOscillation

/-! # A pointwise bound for the retained scalar of a pair of physical strengths -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

private theorem quotient_uniform {z y b Z B : ℂ} {r : ℝ} (hr : 0 ≤ r) (hz : Z ≠ 0)
    (h : ChiralBound z y b) (l : ‖Z‖ ≤ r * ‖z‖) (u : ‖b‖ ≤ r * ‖B‖) :
    z ≠ 0 ∧ 4 * ‖y/z‖^2 ≤ r^2 * ‖B/Z‖ := by
  have hn : z ≠ 0 := by
    intro he
    rw [he,norm_zero,mul_zero] at l
    exact (not_lt.mpr l) (norm_pos_iff.mpr hz)
  refine ⟨hn,?_⟩
  calc
    _ ≤ ‖b‖ / ‖z‖ := by
      rw [le_div_iff₀ (norm_pos_iff.mpr hn),mul_assoc,mul_comm _ ‖z‖]
      exact h.quotient_cost
    _ ≤ _ := by
      rw [norm_div,← mul_div_assoc,div_le_div_iff₀ (norm_pos_iff.mpr hn) (norm_pos_iff.mpr hz)]
      exact (mul_le_mul u l (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).trans_eq (by ring)

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ) (i d : ℕ)

theorem retainedBeam_uniform {b : ℝ} {w : SU2 → ℝ}
    (h : ChiralEntry (cell m B R.L (i+(d+1))) b w) {D : ℝ} (hD : |β (i+1)*K.bind.penalty| ≤ D)
    (x y : Site (cell m B R.L (i+(d+1)))) (hd : x ≠ y) (ρ σ α τ υ γ : Fin 4)
    (s : Orbit (cell m B R.L i)) :
    let O := fun U => latticeField x U (.strength ρ σ α) * latticeField y U (.strength τ υ γ)
    let A := fun U => latticeField x U (.bilinear (decide (α.val < 2))) *
      latticeField y U (.bilinear (decide (γ.val < 2)))
    let z := retainedBeam G m B β i (d+1) b w (fun _ => 1) s
    let Y := retainedBeam G m B β i (d+1) b w O s
    let r := Real.exp (2 * D * Fintype.card (Edge (Site (More (cell m B R.L i)))))
    z ≠ 0 ∧ 4 * ‖Y/z‖^2 ≤ r^2 * ‖expectation b w A‖ := by
  intro O A z Y r
  have ha : Tame A := (Reflection.latticeField_tame _ _).mul (Reflection.latticeField_tame _ _)
  have hz := (sourceBeam_read h (tame_const 1)).1
  have hb := (sourceBeam_read h ha).1
  have l := (goldPush_range G m B β i hD d 0 hz
    (fun u => (sourceBeam_chiral h x y hd ρ σ α τ υ γ u).1) s).2
  have u := (goldPush_range G m B β i hD d 0 hb
    (fun u => (sourceBeam_chiral h x y hd ρ σ α τ υ γ u).2.1) s).1
  rw [← (goldPush_balance G m B β i (d+1) 0 hz).2] at l
  rw [← (goldPush_balance G m B β i (d+1) 0 hb).2] at u
  obtain ⟨hne,he⟩ := retainedBeam_expectation G m B β i (d+1) h ha
  rw [← he]
  exact quotient_uniform (Real.exp_pos _).le hne
    (retainedBeam_chiral G m B β i (d+1) h x y hd ρ σ α τ υ γ s) l u
end
end Paper.Occupied
