import XuGap.TrialEstimates
import XuGap.LastStep

/-!
# A common spectral conclusion

The Hilbert spaces, vacuum vectors, test vectors and Ward charges
can all vary with the sector. Only the two physical constants and
the validity radius of the estimates are shared. The hypothesis
called lift concerns a single sequence of selected bandwidths.
-/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal
namespace XuGap

variable {Λ X V ι κ α : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [MeasurableSpace V] [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {H : Λ → Type*} [∀ l, NormedAddCommGroup (H l)] [∀ l, InnerProductSpace ℂ (H l)]
    {f : ℕ → Λ → ℕ → ℝ} {C T r : ℝ}

theorem common_compression (hf : ∀ K, MeanSmall (f K)) (hr : 0 < r)
    (P : ∀ l, ℝ → H l →L[ℂ] H l)
    (D : ∀ l, ι → ℝ → H l →L[ℂ] H l) (grad : ∀ l, κ → ℝ → H l →L[ℂ] H l)
    (hC : 0 ≤ C)
    (contract : ∀ l x, 0 < x → ‖P l x‖ ≤ 1)
    (restrict : ∀ l i x y, 0 < x → x ≤ y →
      D l i x = (P l x).comp ((D l i y).comp (P l x)))
    (split : ∀ l E, 0 < E → E ≤ r → ∀ m : ℕ,
      magnitude (D l) E ≤ C * (E^5 * (1/2:ℝ)^(3*m) +
        2^(2*m) * magnitude (grad l) E / E))
    (quad : ∀ l e, 0 < e → e ≤ r → ∀ a : ℕ, 2 ≤ a → ∀ n : ℕ,
      magnitude (grad l) (band e (n+1)) ≤
        C * 2^(4*a + 8*n) * (magnitude (D l) (band e n) * magnitude (D l) (band e n)) / e^4 +
        T * (1/2:ℝ)^(44*a + 40*n) * e^6)
    (lift : ∀ (l : ℕ → Λ) (j : ℕ → ℕ), Tendsto j atTop atTop →
      (∀ K, Tendsto (fun m => f K (l m) (j m)) atTop (𝓝 0)) →
      Tendsto (fun m => magnitude (D (l m)) (trialEnergy (j m)) /
        trialEnergy (j m)^5) atTop (𝓝 0)) :
    ∃ d : ℝ, 0 < d ∧ 2*d ≤ r ∧ ∀ l i, D l i (2*d) = 0 := by
  have a (l : Λ) : TrialEstimates (magnitude (D l)) (magnitude (grad l)) C T r :=
    ⟨hC,magnitude_nonneg _,magnitude_nonneg _,
      fun _ _ => magnitude_mono _ _ (contract l) (restrict l),split l,quad l⟩
  obtain ⟨d,hd,h⟩ := common_empty_band (C := 2*C) (T := T) hf
    (fun l => magnitude (D l)) (fun l => magnitude (grad l)) hr
    (fun l => (a l).mono) (fun l _ => (a l).normalize) lift
  let e := min d (r/2)
  have he : 0 < e := lt_min hd (half_pos hr)
  have he' : 2*e ≤ r := by linarith [show e ≤ r/2 from min_le_right _ _]
  refine ⟨e,he,he',fun l => magnitude_zero _ _ ?_⟩
  have hw : 2*e ≤ 2*d := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  exact le_antisymm (((a l).mono _ _ (by positivity) hw).trans_eq (h l)) (magnitude_nonneg _ _)

omit [Nonempty ι] in
/-- At a common outer cutoff, the high-transfer tails of each of
the two charges can still converge at a sector-dependent rate. -/
theorem common_ward (ν : Measure X)
    (U : ∀ l, X → H l →L[ℂ] H l) (Ω : ∀ l, H l) (u : ∀ l, α → H l)
    (P HP : ∀ l, ℝ → H l →L[ℂ] H l)
    (D : ∀ l, ι → ℝ → H l →L[ℂ] H l) (μ : ∀ l, H l → Measure (ℝ × V))
    (zero : ∃ d : ℝ, 0 < d ∧ 2*d ≤ r ∧ ∀ l i, D l i (2*d) = 0)
    (cyclic : ∀ l, Dense (↑(Submodule.span ℂ (range (u l))) : Set (H l)))
    (ward : ∀ l d, 0 < d → 2*d ≤ r →
      WardBand ν (U l) (Ω l) (u l) (P l d) (P l (2*d)) (HP l d) (fun i => D l i (2*d)))
    (fixes : ∀ l d, 0 < d → P l d (Ω l) = Ω l)
    (unique : ∀ l d, 0 < d → ∀ v, HP l d v = 0 →
      P l d v ∈ Submodule.span ℂ ({Ω l} : Set (H l)))
    (spectral : ∀ l d, 0 < d → ∀ v,
      (∫⁻ p in {p : ℝ × V | p.1 ≤ d}, ENNReal.ofReal p.1 ∂μ l v) =
        ENNReal.ofReal (⟪v, HP l d v⟫_ℂ).re)
    (future : ∀ l, ∀ p ∈ jointSupport (μ l), ‖p.2‖ ≤ p.1)
    (boost : ∀ l, ∀ p ∈ jointSupport (μ l), ∀ b : ℝ, 0 < b →
      ∃ q ∈ jointSupport (μ l), q.1 = (b * (p.1 - ‖p.2‖) + (p.1 + ‖p.2‖)/b)/2) :
    ∃ d : ℝ, 0 < d ∧ ∀ l, HP l d = 0 ∧
      LinearMap.range (P l d).toLinearMap = Submodule.span ℂ ({Ω l} : Set (H l)) ∧
      ∀ p ∈ jointSupport (μ l), p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2 := by
  obtain ⟨d,hd,hr,hz⟩ := zero
  refine ⟨d,hd,fun l => ?_⟩
  have hp := (ward l d hd hr).zero_energy (cyclic l) (hz l)
  exact ⟨hp,vacuum_range _ _ _ (fixes l d hd) (unique l d hd) hp,
    sector_invariant_mass _ _ (spectral l) (future l) (boost l) hd hp⟩

#print axioms XuGap.common_compression
#print axioms XuGap.common_ward
end XuGap
