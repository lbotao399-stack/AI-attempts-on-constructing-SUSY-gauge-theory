import XuGap.FourGenerators

/-!
# Bounded actual generators on the common spectral cutoff
Proof draft for the H1 actual JointInterior helper. No new axioms.
Exact donor FourGenerators.lean at #1097 a726649c896765f332f6d4f447f0c0ca4ac64dc9.
Signed independent mathematical supplier /root/945_scope_review, Dec28.
Independent pinned checkout replay after unused premise rename: Lean 4.19.0, lake env lean --trust=0 --stdin, EXIT 0, four declarations each only propext/Classical.choice/Quot.sound; no warnings (Dec28).
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {S : JointSpectrum H} {j : Fin 4}
variable {G : Module.End ℂ S.resolution.smooth}

/-- Exact product of the higher momentum symbol with the smaller energy cutoff. -/
theorem momentumSymbol_cut_product {E F : ℝ} (hEF : E ≤ F) :
    (fun p => momentumSymbol j F p * energySymbol E p) = momentumSymbol j E := by
  funext p
  by_cases hp : ‖p.2‖ ≤ p.1
  · by_cases hc : p.1 ≤ E
    · simp [momentumSymbol, energySymbol, hp, hc, hc.trans hEF]
    · simp [momentumSymbol, energySymbol, hp, hc]
  · simp [momentumSymbol, hp]

/-- The pointwise cutoff identity in IsTranslationGenerator plus spectral
exhaustion identifies the actual unbounded generator applied to a cutoff
vector, not just its compressed output. -/
theorem IsTranslationGenerator.actual_on_cut
    (h : IsTranslationGenerator S j G) {E : ℝ} (_he : 0 ≤ E) (v : H) :
    (G ⟨S.cut E v, S.cut_smooth E v⟩ : H) =
      S.read (momentumSymbol j E) v := by
  let u : S.resolution.smooth := ⟨S.cut E v, S.cut_smooth E v⟩
  change (G u : H) = S.read (momentumSymbol j E) v
  have hlim := S.cut_tendsto (G u : H)
  have hlarge : ∀ᶠ n : ℕ in atTop, E ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop E)
  have hc : ∀ᶠ n : ℕ in atTop,
      S.cut (n : ℝ) (G u : H) = S.read (momentumSymbol j E) v := by
    filter_upwards [hlarge] with n hn
    rw [h (n : ℝ) (by positivity) u]
    change S.read (momentumSymbol j (n : ℝ)) (S.cut E v) =
      S.read (momentumSymbol j E) v
    rw [← ContinuousLinearMap.mul_apply, JointSpectrum.cut,
      ← S.mul (momentum_bounded _ _) (energySymbol_bounded _),
      momentumSymbol_cut_product hn]
  have hlim' : Tendsto (fun n : ℕ => S.cut (n : ℝ) (G u : H)) atTop
      (𝓝 (S.read (momentumSymbol j E) v)) :=
    tendsto_const_nhds.congr' (EventuallyEq.symm hc)
  exact tendsto_nhds_unique hlim hlim'

/-- A generator on the common domain commutes with the cutoff, even though
it is not assumed bounded on the ambient Hilbert space. -/
theorem IsTranslationGenerator.actual_reduce
    (h : IsTranslationGenerator S j G) {E : ℝ} (he : 0 ≤ E)
    (v : S.resolution.smooth) :
    S.cut E (G v : H) = (G ⟨S.cut E v, S.cut_smooth E v⟩ : H) := by
  rw [h E he v, h.actual_on_cut he (v : H)]

/-- The generator sends every actually cutoff-supported smooth vector to
the same bounded symbol read on that band. -/
theorem IsTranslationGenerator.actual_fixed
    (h : IsTranslationGenerator S j G) {E : ℝ} (he : 0 ≤ E)
    (v : S.resolution.smooth) (hv : S.cut E v = (v : H)) :
    (G v : H) = S.read (momentumSymbol j E) v := by
  have hv' : (⟨S.cut E v, S.cut_smooth E v⟩ : S.resolution.smooth) = v :=
    Subtype.ext hv
  simpa only [hv'] using h.actual_on_cut he (v : H)

#print axioms XuGap.momentumSymbol_cut_product
#print axioms XuGap.IsTranslationGenerator.actual_on_cut
#print axioms XuGap.IsTranslationGenerator.actual_reduce
#print axioms XuGap.IsTranslationGenerator.actual_fixed

end XuGap
