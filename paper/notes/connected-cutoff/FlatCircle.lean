import FlatRadicand
import FlatTail
import FlatPhase

/-! # Uniform quadratic estimate for the normalized phase product

This implication starts at the Fourier expansion of the logarithmic
remainder in FlatCircle.md. It permits the number of phases and all
test coefficients to vary with the side.
-/
namespace Paper.Reflection
variable {N : ℕ} {ι α : Type*} [Fintype ι]

theorem flat_circle_bound
    (hn : 1 ≤ N) (hN : 3072 * (N:ℝ)^3 * (2/3:ℝ)^N ≤ 1)
    (s : Finset α) (hs : s.card ≤ N^3)
    (u : α → ℝ) (hu : ∀ p ∈ s, 0 ≤ u p)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (K : ι → ι → ℂ) (L : ι → ι → α → ℂ)
    (f : ι → ι → α → ℕ → ℂ)
    (hK : ∀ i j, K i j = flatPhase s u z i j * Complex.exp (∑ p ∈ s, L i j p))
    (hf : ∀ i j p, p ∈ s → HasSum (f i j p) (L i j p))
    (hb : ∀ i j p, p ∈ s → ∀ l, ‖f i j p l‖ ≤ 1024*(2/3:ℝ)^((l+1)*N))
    (c : ι → ℂ) :
    -(6144 * (N:ℝ)^3 * (2/3:ℝ)^N) * (∑ i, ‖c i‖)^2 ≤
      (∑ i, ∑ j, c i * star (c j) * K i j).re := by
  refine flat_phase_perturb s u hu z K ?_ c
  intro i j
  rw [hK]
  refine (flat_alias_error (flat_phase_norm s u hu z hz i j)
    (flat_alias_bound hn s hs (f i j) (L i j) (hf i j) (hb i j)) hN).trans_eq ?_
  ring

end Paper.Reflection
