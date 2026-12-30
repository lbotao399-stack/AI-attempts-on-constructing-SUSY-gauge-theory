import OrderedMass.Sampling
import OrderedMass.Ordered

/-! At each cutoff the real gauge integral is a polynomial with a unique continuation. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Polynomial MeasureTheory LatticeGap XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Compact
variable {n : ℕ} [NeZero n]

def integral (β b : ℝ) (O : Config n → Obs n) (t : ℝ) : ℂ :=
  ∫ U, (gaugeDensity β U : ℂ) * berezin U (t*b) (O U) ∂linkMeasure n

theorem constant_berezin (b : ℝ) (w : Obs n) :
    family fun t (U : Config n) => berezin U (t*b) w := by
  simp only [berezin, LinearMap.comp_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, smul_eq_mul]
  apply family_sum
  intro l _
  exact family_mul (family_const _) (field b _ _)

theorem varying_berezin (b : ℝ) {O : Config n → Obs n} (h : O ∈ Good n) :
    family fun t U => berezin U (t*b) (O U) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c,_,w,rfl⟩ := hx
    simp only [map_smul, smul_eq_mul]
    exact family_mul (family_const _) (constant_berezin b w)
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact family_const _
  | add a b ha hb ih jh =>
    simp only [Pi.add_apply, map_add]
    exact family_add ih jh
  | smul r x hx ih =>
    simp only [Pi.smul_apply, map_smul, smul_eq_mul]
    exact family_mul (family_const _) ih

theorem integral_poly (β b : ℝ) {O : Config n → Obs n} (h : O ∈ Good n) :
    ∃ p : ℂ[X], represents p (integral β b O) := by
  exact quadrature (family_mul (family_const fun U => (gaugeDensity β U : ℂ))
    (varying_berezin b h)) fun t => good_integrable β (t*b) h

theorem integral_unique (β b : ℝ) {O : Config n → Obs n} (h : O ∈ Good n) :
    ∃! p : ℂ[X], represents p (integral β b O) := by
  obtain ⟨p,hp⟩ := integral_poly β b h
  exact ⟨p,hp,fun _ hq => rigid hq hp⟩

#print axioms OrderedMass.integral
#print axioms OrderedMass.constant_berezin
#print axioms OrderedMass.varying_berezin
#print axioms OrderedMass.integral_poly
#print axioms OrderedMass.integral_unique

end OrderedMass
end
