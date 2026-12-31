import ChargeLimit.IntegralForm
import ChargeLimit.LocalMoments
import ChargeLimit.EnergyMean

/-! Temperedness of the mean is automatic. In particular, a
probability law on scalar Wightman sectors needs only the first
absolute moments of the word readings. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.GNS
open Physical Ordered
variable {S : Type} [MeasurableSpace S] {P : Measure S}
  {M : S → Word → ℂ} {m : Word → ℂ}

lemma LocalMoments.slot (h : LocalMoments m) (a b : Word) (l : Paper.Field) :
    IsForm fun f => m (a ++ (l,f)::b) := by
  obtain ⟨T,W,_,he⟩ := h.cyclic
  rw [← he]
  exact Tubes.form W a b l

namespace WordMean
variable (h : WordMean P M m) (hs : ∀ᵐ s ∂P, LocalMoments (M s))
include h hs

lemma slot (a b : Word) (l : Paper.Field) :
    IsForm fun f => m (a ++ (l,f)::b) := by
  simp_rw [← (h _).mean]
  exact integral_form (a:=fun s f => M s (a ++ (l,f)::b))
    (hs.mono fun _ g => g.slot a b l) (fun f => (h _).integrable)

lemma slot_pair (u a b : Word) (l : Paper.Field) :
    IsForm fun f => entry m u (a ++ (l,f)::b) := by
  induction u generalizing a with
  | nil => exact h.slot hs a b l
  | cons e u ih =>
    rcases e with ⟨j,g⟩
    simp only [entry]
    exact IsForm.sum (fun i => ih ((i,mirror g)::a)) (conjugation j)

variable [IsProbabilityMeasure P]

theorem local_mean : LocalMoments m where
  invariant := h.invariant (hs.mono fun _ g => g.invariant)
  fields := {
    unit := by
      rw [← (h []).mean]
      have he : (fun s => M s []) =ᵐ[P] (fun _ => 1) := hs.mono fun _ g => g.fields.unit
      rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]
    positive := h.positive (hs.mono fun _ g => g.fields.positive)
    linear l z f g u v := (h.slot_pair hs u [] v l).linear z f g
    tempered l u v := (h.slot_pair hs u [] v l).continuous
    local_ l r f g hd u v := by
      rw [← (h.pair u ((l,f)::(r,g)::v)).mean,← (h.pair u ((r,g)::(l,f)::v)).mean,
        ← integral_const_mul]
      exact integral_congr_ae (hs.mono fun _ G => G.fields.local_ l r f g hd u v)
    antisymmetric ρ σ α f u v := by
      rw [← (h.pair u ((.strength ρ σ α,f)::v)).mean,← (h.pair u ((.strength σ ρ α,f)::v)).mean,
        ← integral_neg]
      exact integral_congr_ae (hs.mono fun _ G => G.fields.antisymmetric ρ σ α f u v)
  }

omit hs in
theorem spectral (hs' : ∀ᵐ s ∂P, SpectralMoments (M s)) : SpectralMoments m := by
  have hp := h.local_mean (hs'.mono fun _ g => ⟨g.fields,g.invariant⟩)
  exact ⟨hp.fields,hp.invariant,h.energy (hs'.mono fun _ g => g.energy)⟩

end WordMean
end ChargeLimit.GNS
