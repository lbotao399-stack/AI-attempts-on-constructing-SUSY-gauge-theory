import WardAssembly
import WordReadings

/-! The two ordered limits, vacuum estimate and fixed-radius unit-ball
test are pulled back from the original theory, without new estimates. -/
namespace Paper
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

namespace WardInputs

theorem restrict {Ω : T.restrictToWords.domain} {z y w : ℂ}
    (H : WardInputs T (T.wordInclusion Ω) z y w) :
    WardInputs T.restrictToWords Ω z y w where
  conserved := T.restrict_conserved H.conserved
  vacuum := by
    intro α h hh
    simp_rw [T.restrict_mixedRegulated]
    exact H.vacuum α h hh
  mixed := by
    intro α β v s hv hs
    rw [funext (T.restrict_mixedRegulated z y chargeSequence chargeSequence α β
      (T.restrictToWords.word v Ω) (T.restrictToWords.word s Ω))]
    simp only [T.restrict_word,T.restrict_word_val]
    exact H.mixed α β v s hv hs
  same := by
    intro α β v s hv hs
    rw [funext (T.restrict_sameRegulated z y chargeSequence chargeSequence α β
      (T.restrictToWords.word v Ω) (T.restrictToWords.word s Ω))]
    simp only [T.restrict_word]
    exact H.same α β v s hv hs
  action := by
    intro α u f hf s hs
    have he (x : T.restrictToWords.domain) : (x:T.restrictToWords.H) = (T.wordInclusion x:T.H) :=
      rfl
    rw [he,T.restrict_actionDefect,T.restrict_word]
    exact H.action α u f hf s hs

end WardInputs

namespace IsWightman

/-- Sector reduction with no generation assumption on the input domain.
Only the first, nonzero connected two-point clause of interaction is used. -/
theorem supersymmetry_of_original_ward (hw : IsWightman T)
    (cov : ChargeCovariance) {Ω : T.domain} (hΩ : (Ω:T.H) = T.vacuum)
    (hne : ∃ f g, T.twoPoint Ω f g ≠ 0)
    {z y w : ℂ} (H : WardInputs T Ω z y w) :
    Nonempty (Supersymmetry T.restrictToWords) := by
  let Ω' : T.restrictToWords.domain := ⟨_,hw.word_restriction.vacuum_mem⟩
  have he : T.wordInclusion Ω' = Ω := Subtype.ext hΩ.symm
  have H' : WardInputs T (T.wordInclusion Ω') z y w := he.symm ▸ H
  have hne' : ∃ f g, T.restrictToWords.twoPoint Ω' f g ≠ 0 := by
    obtain ⟨f,g,hfg⟩ := hne
    exact ⟨f,g,by rw [T.restrict_twoPoint,he]; exact hfg⟩
  exact hw.word_restriction.supersymmetry_on_word_domain cov (Ω:=Ω') rfl
    (hw.restricted_word_span Ω' rfl) hne' H'.restrict

end IsWightman
end
end Paper
