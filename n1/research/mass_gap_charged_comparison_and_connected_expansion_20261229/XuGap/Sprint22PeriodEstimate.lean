import XuGap.Sprint22TerminalRows
import XuGap.Sprint22ScalarTail
import XuGap.Sprint22SelectedCutoffs

/-! Assembly for a fixed pair. The original numerator J and vacuum Z
must be identified with the two indicated integrals using one common
compensation. The theorem does not construct that identification. -/
noncomputable section
namespace XuGap.Sprint22
open Real MeasureTheory
open scoped InnerProductSpace

/-- A compact pair separated on a line stays separated on every
sufficiently large circle. This checks all windings including the seam. -/
theorem large_period_gap {y z B δ : ℝ} {m d : ℕ} (hm : 0 < m)
    (hy : |y| ≤ B) (hz : |z| ≤ B) (hδ : δ ≤ |y - z|) (hd : 2 * B + δ ≤ d)
    (k : ℤ) : δ ≤ |y - z - k * ((d * m : ℕ) : ℝ) / m| := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Nat.cast_mul, ← mul_assoc, mul_div_cancel_right₀ _ hm'.ne']
  by_cases hk : k = 0
  · simpa [hk] using hδ
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have hk0 : (0 : ℤ) < |k| := abs_pos.mpr hk
    exact_mod_cast (show (1 : ℤ) ≤ |k| by omega)
  have hlow : (d : ℝ) ≤ |(k : ℝ) * d| := by
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (d : ℝ) by positivity)]
    exact le_mul_of_one_le_left (by positivity) hk1
  have hu : |(k : ℝ) * d| ≤ |y - z| + |y - z - (k : ℝ) * d| := by
    simpa only [sub_sub_cancel] using abs_sub (y - z) (y - z - (k : ℝ) * d)
  linarith [abs_sub y z]

theorem terminalPrice_nonneg (B C m : ℕ) {Kc K₁ K₂ : ℝ} (hc : 0 ≤ Kc)
    (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) : 0 ≤ terminalPrice B C m Kc K₁ K₂ := by
  have h := coverPrice_nonneg B C
  unfold terminalPrice
  positivity

/-- The period-independent constants use a fixed box. Inserting a new
profile in every translated cell would change the support hypotheses.
The price b is the deficit in the selected vacuum floor. -/
theorem marked_period_estimate {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {d m L B C : ℕ} [NeZero d] [NeZero m] [NeZero L]
    {δ μ G ε Kc K₁ K₂ M b : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hμ : 1 < μ)
    (hG : 0 ≤ G) (hε : 0 ≤ ε) (hc : 0 ≤ Kc) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂)
    (S : Finset ℕ) (scalar : ℕ → ℂ)
    (hs : ∀ s ∈ S, ∃ r : Rows ℂ (d * (m * L ^ s)) (m * L ^ s) B C (ε * G ^ s),
      scalar s = r.collect ∧
      ∀ o n, r.layer.fee o n ≠ 0 → Bridge (m * L ^ s) C n δ (μ ^ s) o)
    (ν : Measure X) [IsProbabilityMeasure ν] (Ω : H) (ket : X → H) (A : X → H →L[ℂ] H)
    (hA : ∀ᵐ x ∂ν, ∃ (c : Rows (H →L[ℂ] H) (d * m) m B C (Kc * ε))
      (u : Rows (H →L[ℂ] H) (d * m) m B C (K₁ * ε))
      (v : Rows (H →L[ℂ] H) (d * m) m B C K₂) (phase : ℂ),
      ‖phase‖ = 1 ∧ A x = c.collect + phase • (u.collect * v.collect))
    (hΩ : ‖Ω‖ = 1) (hu : Integrable (fun x => ⟪Ω, ket x⟫_ℂ) ν)
    (hv : Integrable (fun x => ⟪Ω, A x (ket x)⟫_ℂ) ν)
    (hket : ∀ᵐ x ∂ν, ‖ket x‖ ≤ exp (M * ((d : ℝ) * m) ^ 4))
    (J Z scale : ℂ) (hne : scale ≠ 0)
    (hZ : scale * Z = ∫ x, ⟪Ω, ket x⟫_ℂ ∂ν)
    (hJ : scale * J = ∫ x, (∑ s ∈ S, scalar s) * ⟪Ω, ket x⟫_ℂ + ⟪Ω, A x (ket x)⟫_ℂ ∂ν)
    (hD : exp ((M - b) * ((d : ℝ) * m) ^ 4) / 2 ≤ ‖scale * Z‖) :
    ‖J / Z‖ ≤ (clusterPrice B C m L δ μ G +
      2 * terminalPrice B C m Kc K₁ K₂ * exp (b * ((d : ℝ) * m) ^ 4)) * ε := by
  rw [← mul_div_mul_left J Z hne, hJ, hZ]
  rw [hZ] at hD
  refine normalized_period_pair hC hδ hμ hG hε S scalar ?_ ν Ω ket
    (fun x w => A x w) hΩ (terminalPrice_nonneg B C m hc h₁ h₂) hu hv hket ?_ hD
  · intro s hS
    obtain ⟨r,hr,hb⟩ := hs s hS
    rw [hr]
    exact ⟨r.layer, r.norm_collect (Nat.pos_of_ne_zero (NeZero.ne _)), hb⟩
  · filter_upwards [hA] with x hx
    obtain ⟨c,u,v,phase,hphase,he⟩ := hx
    rw [he]
    exact terminal_action (Nat.pos_of_ne_zero (NeZero.ne _)) c u v phase hphase

end XuGap.Sprint22
end

#print axioms XuGap.Sprint22.large_period_gap
#print axioms XuGap.Sprint22.terminalPrice_nonneg
#print axioms XuGap.Sprint22.marked_period_estimate
