import ChargeLimit.AggregateEnergy

/-! Exact equivalence of aggregate and sectorwise energy. The average
table does not need to be a vacuum sector. -/
noncomputable section
open Paper Filter MeasureTheory Complex
namespace ChargeLimit.GNS.WordMean
open Physical Ordered Spectral
variable {S : Type*} [MeasurableSpace S] {P : Measure S}
  {M : S → Word → ℂ} {m : Word → ℂ}

lemma energy (h : WordMean P M m)
    (hs : ∀ᵐ s ∂P, EnergyNumbers (entry (M s))) : EnergyNumbers (entry m) := by
  intro z v
  have he : MeanValue P
      (fun s => ∑ μ, spin z μ * gram (entry (M s)) v (-I • velocitySum μ v))
      (∑ μ, spin z μ * gram (entry m) v (-I • velocitySum μ v)) :=
    MeanValue.sum _ fun _ _ => MeanValue.scale _ (h.form _ _)
  have hb : (∫ s, (∑ μ, spin z μ * gram (entry (M s)) v (-I • velocitySum μ v)).re ∂P) =
      (∑ μ, spin z μ * gram (entry m) v (-I • velocitySum μ v)).re :=
    (integral_re he.integrable).trans (congrArg Complex.re he.mean)
  rw [← hb]
  exact integral_nonneg_of_ae (hs.mono fun _ g => g z v)

variable [IsProbabilityMeasure P] {D : S → Data} {E : Data}

lemma fields (h : WordMean P M E.moment) (hr : Regular E)
    (hs : ∀ᵐ s ∂P, CoreNumbers (M s)) : FieldNumbers E.moment where
  unit := by
    rw [← (h []).mean]
    have he : (fun s => M s []) =ᵐ[P] (fun _ => 1) := hs.mono fun _ g => g.unit
    rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]
  positive := h.positive (hs.mono fun _ g => g.positive)
  linear l z f g u v := (hr.entry_form l u v).linear z f g
  tempered l u v := (hr.entry_form l u v).continuous
  local_ l r f g hd u v := by
    rw [← (h.pair u ((l,f)::(r,g)::v)).mean,← (h.pair u ((r,g)::(l,f)::v)).mean,
      ← integral_const_mul]
    exact integral_congr_ae (hs.mono fun _ G => G.local_ l r f g hd u v)
  antisymmetric ρ σ α f u v := by
    rw [← (h.pair u ((.strength ρ σ α,f)::v)).mean,← (h.pair u ((.strength σ ρ α,f)::v)).mean,
      ← integral_neg]
    exact integral_congr_ae (hs.mono fun _ G => G.antisymmetric ρ σ α f u v)

theorem energy_iff (h : WordMean P (fun s => (D s).moment) E.moment)
    (hr : Regular E) (hs : ∀ᵐ s ∂P, BasicData (D s)) :
    EnergyNumbers (entry E.moment) ↔ ∀ᵐ s ∂P, WightmanData (D s) := by
  have hp := h.fields hr (hs.mono fun _ g => g.numbers)
  have hi := h.invariant (hs.mono fun _ g => g.numbers.invariant)
  exact ⟨fun hb => h.compact.spectrum hs ((energy_iff_table hp hi).mp hb),
    fun hw => h.energy (hw.mono fun _ g => g.energy)⟩

end ChargeLimit.GNS.WordMean
