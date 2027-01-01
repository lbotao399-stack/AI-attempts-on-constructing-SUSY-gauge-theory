import XuGap.RealBand
import XuGap.Spectrum
import XuGap.Ward

/-!
# Xu §7 from the transfer estimates and the smeared translation identity

The hypotheses name the physical compressions and the two separate
high-transfer limits. The low part of the charge and its adjoint are
actual weak integrals. The conclusion includes the full cyclic space.
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped InnerProductSpace ENNReal

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]

variable {X : Type*} [MeasurableSpace X] {α : Type*}

/-- The estimates on the compressed hook tensor and its first derivatives.
The split is stated before division by the fifth power of the outer energy. -/
structure BandEstimates (P : ℝ → H →L[ℂ] H)
    (D : ι → ℝ → H →L[ℂ] H) (grad : κ → ℝ → H →L[ℂ] H) (e₀ : ℝ) : Prop where
  contract : ∀ x, 0 < x → ‖P x‖ ≤ 1
  restrict : ∀ i x y, 0 < x → x ≤ y → D i x = (P x).comp ((D i y).comp (P x))
  small : ∀ δ : ℝ, 0 < δ → ∃ e, 0 < e ∧ e ≤ e₀ ∧ magnitude D e ≤ δ * e^5
  bounds : ∃ C T : ℝ, 0 ≤ C ∧
    (∀ E, 0 < E → E ≤ e₀ → ∀ m : ℕ,
      magnitude D E ≤ C * (E^5 * (1/2:ℝ)^(3*m) + 2^(2*m) * magnitude grad E / E)) ∧
    (∀ e, 0 < e → e ≤ e₀ → ∀ l : ℕ, 2 ≤ l → ∀ n : ℕ,
      magnitude grad (band e (n+1)) ≤
        C * 2^(4*l + 8*n) * (magnitude D (band e n) * magnitude D (band e n)) / e^4 +
        T * (1/2:ℝ)^(44*l + 40*n) * e^6)

theorem BandEstimates.zero_compression {P : ℝ → H →L[ℂ] H}
    {D : ι → ℝ → H →L[ℂ] H} {grad : κ → ℝ → H →L[ℂ] H} {e₀ : ℝ}
    (h : BandEstimates P D grad e₀) :
    ∃ e, 0 < e ∧ e ≤ e₀ ∧ ∀ i, D i (e/2) = 0 := by
  obtain ⟨C,T,hC,split,quad⟩ := h.bounds
  obtain ⟨e,he,hle,hzero⟩ := empty_band (magnitude D) (magnitude grad) C T e₀ hC
    (magnitude_nonneg D) (magnitude_nonneg grad)
    (fun _ _ hx hxy _ => magnitude_mono D P h.contract h.restrict hx hxy) h.small split quad
  exact ⟨e,he,hle,magnitude_zero D _ hzero⟩

/-- On the same cutoff the vector spectral measures have no low positive
support, and every nonzero momentum has mass at least that cutoff. -/
theorem sector_invariant_mass {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    (μ : H → Measure (ℝ × V)) (HP : ℝ → H →L[ℂ] H)
    (spectral : ∀ d : ℝ, 0 < d → ∀ v,
      (∫⁻ p in {p : ℝ × V | p.1 ≤ d}, ENNReal.ofReal p.1 ∂μ v) =
        ENNReal.ofReal (⟪v, HP d v⟫_ℂ).re)
    (future : ∀ p ∈ jointSupport μ, ‖p.2‖ ≤ p.1)
    (boost : ∀ p ∈ jointSupport μ, ∀ u : ℝ, 0 < u → ∃ q ∈ jointSupport μ,
      q.1 = (u * (p.1 - ‖p.2‖) + (p.1 + ‖p.2‖)/u)/2)
    {d : ℝ} (hd : 0 < d) (hzero : HP d = 0) :
    ∀ p ∈ jointSupport μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2 :=
  invariant_gap _ hd future boost (fun _ hp =>
    energy_gap μ (measure_empty μ (HP d) (spectral d hd) hzero) hp)

end XuGap
