import XuGap.WardClass
import XuGap.WardMeasuredPath

/-!
# Index-resolved Ward identities for the original source

These are restrictions of the fixed common numerator. In particular
we never divide by the vacuum contribution in a nonzero index class.
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

variable (r : XuGap.ActualU1FiniteRegulator) {I : Type} {R : LinkRotation r.geometry.n}
    (s : External r.geometry.n I) (h : s.Smooth R) (l : List I)
    {x dx : Word r} {c : r.gaugeConfig → ℂ}

theorem reading_along (hx : Carried R x dx) (hc : ∀ U, WilsonOpen U → Along R.flow c U)
    (U : r.gaugeConfig) :
    Along R.flow ((linkSources r s h).reading x c l) U := by
  rw [Sources.scalar_word]
  have ht := (s.carried h (hx.scale hc) l).along r.beta masslessTuning U
  apply along_congr (ht.times (along_const (XuGap.actualU1VacuumDenominator r)⁻¹))
  exact Filter.Eventually.of_forall fun V => by rw [normalized_source,div_eq_mul_inv]

theorem reading_dead (x : Word r) (c : r.gaugeConfig → ℂ)
    (U : r.gaugeConfig) (hz : gaugeDensity r.beta U = 0) :
    (linkSources r s h).reading x c l U = 0 := by
  rw [Sources.scalar_word,normalized_source,(centered_dead R r.beta masslessTuning U hz).1]
  rw [LinearMap.zero_apply,zero_div]

theorem rate_dead (hx : Carried R x dx) (hc : ∀ U, WilsonOpen U → Along R.flow c U)
    (U : r.gaugeConfig) (hz : gaugeDensity r.beta U = 0) :
    (linkSources r s h).rate R x c l U = 0 := by
  obtain ⟨ha,hb⟩ := centered_dead R r.beta masslessTuning U hz
  rw [rate_equation r s h l hx hc,normalizedLink,s.divergence_eq,carriedResponse,ha,hb]
  simp only [LinearMap.zero_apply,zero_add,zero_div]

theorem indexed_link_ward (hx : Travels R x) (hc : ∀ U, WilsonOpen U → Along R.flow c U)
    (j : ℤ) :
    (∫ U in liveClass r j, (linkSources r s h).rate R x c l U ∂linkMeasure r.geometry.n) = 0 := by
  obtain ⟨dx,hx⟩ := hx
  exact class_haar r R (reading_along r s h l hx hc) (reading_dead r s h l x c)
    (rate_dead r s h l hx hc) j

#print axioms XuGap.Measured.reading_along
#print axioms XuGap.Measured.reading_dead
#print axioms XuGap.Measured.rate_dead
#print axioms XuGap.Measured.indexed_link_ward

end XuGap.Measured
