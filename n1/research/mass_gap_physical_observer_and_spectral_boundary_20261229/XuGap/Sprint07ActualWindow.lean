import XuGap.Sprint07PathObserver
import XuGap.Sprint07SingularGram
import XuGap.Sprint07ProjectedMass

/-!
For the original four-dimensional regulator, test optimal rows on the
regular space using the full singular-Gram normalization. Then derive
a smaller sufficient test restricted to a finite spectral window.
-/

noncomputable section
namespace XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01 LinearMap
open scoped InnerProductSpace

variable {n m : ℕ} [NeZero n] (U : Config n) {Y : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
  (B : Fine n →ₗ[ℂ] Y) (q τ : ℝ)

/-- Full Gram normalization on B, then restriction to regular vectors.
Here q = q₀² and τ = (a δ)². -/
def HiddenGap : Prop :=
  ∀ u, mask U q u = u → normalized B u = 0 → τ * ‖u‖^2 ≤ ‖dirac U u‖^2

theorem hidden_iff_optimal :
    HiddenGap U B q τ ↔
      OptimalRows (basis U) (activeEnergy (energy U) q τ) τ τ (B.comp (mask U q)) := by
  unfold HiddenGap
  simp_rw [normalized_zero_iff]
  exact actual_hidden_iff U B q τ

/-- Necessity on all strictly high clusters, arbitrarily close to τ. The
same linear family works at every shell width and for every subdivision. -/
theorem simultaneous_shells (h : HiddenGap U B q τ) :
    ∃ Z : Fine n →ₗ[ℂ] Y, ∀ w,
      Matches (basis U) (activeEnergy (energy U) q τ) τ τ w (observed U B q (Z w)) ∧
      mass (basis U) (activeEnergy (energy U) q τ) τ τ (observed U B q (Z w)) ≤ ‖w‖^2 ∧
      ∀ ρ : ℝ, τ ≤ ρ → ∀ s : Finset (Slot n),
        (∀ i ∈ s, q ≤ energy U i ∧ τ < energy U i ∧ energy U i ≤ ρ) →
        ∑ i ∈ s, ‖⟪B (basis U i), Z w⟫_ℂ‖^2 ≤ (ρ - τ) * ‖w‖^2 := by
  obtain ⟨Z, hZ⟩ := (hidden_iff_optimal U B q τ).mp h
  refine ⟨Z, fun w => ?_⟩
  obtain ⟨hw, hm, _⟩ := hZ w
  have he : adjoint (B.comp (mask U q)) (Z w) = observed U B q (Z w) :=
    actual_row (basis U) (energy U) q B _
  rw [he] at hw hm
  refine ⟨hw, hm, fun ρ hρ s hs => ?_⟩
  have hspec : ∀ i ∈ s, τ < activeEnergy (energy U) q τ i ∧
      activeEnergy (energy U) q τ i ≤ ρ := by
    intro i hi
    rw [activeEnergy, if_pos (hs i hi).1]
    exact (hs i hi).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hρ))
  apply le_trans _ (shell_mass (basis U) _ τ τ ρ le_rfl _ s hspec hρ)
  apply Finset.sum_le_sum
  intro i hi
  rw [projected_coefficient, if_pos (hs i hi).1]

variable {Ω : Type*} [Fintype Ω]
  (p : Site m → Site n × Ω → ℝ)
  (T : Site m → Site n × Ω → Fibre →ₗᵢ[ℂ] Fibre)
  (b σ : ℝ)

/-- A test involving no high spectral rows at or above ρ. Only the
intermediate excess and the measured output norm are charged. -/
theorem path_window (μ ρ : ℝ) (hτ : τ ≤ μ) (hρ : μ < ρ)
    (hp : ∀ r a, 0 ≤ p r a) (hr : ∀ r, ∑ a, p r a = 1)
    (hc : ∀ t, b^4 * (∑ r, ∑ o, p r (t, o)) = 1)
    (h : ∀ w, ∃ y,
      Matches (basis U) (activeEnergy (energy U) q τ) τ μ w
        (observed U (retained p T b σ) q y) ∧
      σ^2 * ‖y‖^2 + window (basis U) (activeEnergy (energy U) q τ) τ μ ρ
        (observed U (retained p T b σ) q y) ≤
        (ρ - τ) * ‖w‖^2 + credit (activeEnergy (energy U) q τ) τ w) :
    HiddenGap U (retained p T b σ) q τ := by
  unfold HiddenGap
  simp_rw [normalized_zero_iff]
  apply actual_buffer U _ q τ μ hτ
  intro w
  obtain ⟨y, hy, hpay⟩ := h w
  refine ⟨y, hy, mass_of_window _ _ _ _ ρ hτ (hτ.trans_lt hρ) _ _ hy _ ?_ hpay⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) (regular_norm (basis U) (energy U) q _) 2).trans
    (dual_bound p T b σ hp hr hc y)

end XuGap.Sprint07.Actual

#print axioms XuGap.Sprint07.Actual.HiddenGap
#print axioms XuGap.Sprint07.Actual.hidden_iff_optimal
#print axioms XuGap.Sprint07.Actual.simultaneous_shells
#print axioms XuGap.Sprint07.Actual.path_window
