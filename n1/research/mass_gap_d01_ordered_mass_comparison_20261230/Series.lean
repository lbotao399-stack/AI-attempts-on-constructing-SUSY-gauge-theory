import OrderedMass.Compensator
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Majorants on the precise doubled circle, with no estimate on the normalized insertion. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Metric
variable {R A B : ℝ} {w : ℂ} {p q : ℂ → ℂ}
variable {χ : ℂ → ℂ} {C : ℝ}

structure Coefficients (A : ℝ) (f : ℂ → ℂ) : Prop where
  exists_series : ∃ (u : ℕ → ℂ) (b : ℝ), b ≤ A ∧
    HasSum (fun j => ‖u j‖ * 2^(j+1)) b ∧
    ∀ z ∈ sphere (0:ℂ) 2, HasSum (fun j => u j * z^(j+1)) (f z)

theorem Coefficients.bound (h : Coefficients A p) (z : ℂ) (hz : z ∈ sphere (0:ℂ) 2) :
    ‖p z‖ ≤ A := by
  obtain ⟨u,b,hb,hm,hu⟩ := h.exists_series
  refine ((hu z hz).norm_le_of_bounded hm ?_).trans hb
  intro j
  simp only [norm_mul, norm_pow, show ‖z‖ = 2 from by simpa using hz, le_refl]

theorem simple_payment (hχ : DiffContOnCl ℂ χ (ball 0 2))
    (hp : DiffContOnCl ℂ p (ball 0 2)) (hq : DiffContOnCl ℂ q (ball 0 2))
    (h₀ : χ 0 * q 0 = 1) (hc : ‖χ 0 * p 0‖ ≤ C)
    (ha : ∀ z ∈ sphere (0:ℂ) 2, ‖change χ p z‖ ≤ A)
    (hb : ∀ z ∈ sphere (0:ℂ) 2, ‖change χ q z‖ ≤ B) (hB : B ≤ 1/2) :
    Payment 2 (A + C * B) χ p q := by
  refine ⟨hχ,h₀,Or.inl ⟨rfl,?_,?_⟩⟩
  · rw [← change_empty h₀]
    exact (angular_le (by norm_num) (on_boundary (change_regular hχ hq)) hb).trans hB
  · apply angular_le (by norm_num) (on_boundary (defect_regular hχ hp hq))
    intro z hz
    exact change_estimate h₀ z hc (ha z hz) (hb z hz)

theorem series_payment (hχ : DiffContOnCl ℂ χ (ball 0 2))
    (hp : DiffContOnCl ℂ p (ball 0 2)) (hq : DiffContOnCl ℂ q (ball 0 2))
    (h₀ : χ 0 * q 0 = 1) (hc : ‖χ 0 * p 0‖ ≤ C)
    (ha : Coefficients A (change χ p)) (hb : Coefficients B (change χ q))
    (hB : B ≤ 1/2) : Payment 2 (A + C * B) χ p q :=
  simple_payment hχ hp hq h₀ hc ha.bound hb.bound hB

#print axioms OrderedMass.Coefficients
#print axioms OrderedMass.Coefficients.bound
#print axioms OrderedMass.simple_payment
#print axioms OrderedMass.series_payment

end OrderedMass
end
