import OrderedMass.Insertion

/-! Integrate a finite mixed correction on the original measurable gauge space. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Polynomial MeasureTheory LatticeGap XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Compact
variable {n : ℕ} [NeZero n]

def numerator (β b : ℝ) (A : ℝ → Config n → Obs n) (t : ℝ) : ℂ :=
  integral β b (A t) t

theorem jet_berezin (b : ℝ) {A : ℝ → Config n → Obs n} (h : A ∈ jets n) :
    family fun t U => berezin U (t*b) (A t U) := by
  induction h using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨p,v,hv,rfl⟩ := hB
    simp only [Pi.smul_apply, map_smul, smul_eq_mul]
    exact family_mul (family_uniform _) (varying_berezin b hv)
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact family_const _
  | add A B _ _ i j =>
    simp only [Pi.add_apply, map_add]
    exact family_add i j
  | smul r x _ ih =>
    simp only [Pi.smul_apply, map_smul, smul_eq_mul]
    exact family_mul (family_const _) ih

theorem jet_integral (β b : ℝ) {A : ℝ → Config n → Obs n} (h : A ∈ jets n) :
    ∃ p : ℂ[X], represents p (numerator β b A) :=
  quadrature (family_mul (family_const fun U => (gaugeDensity β U : ℂ))
    (jet_berezin b h)) fun t => good_integrable β (t*b) (jet_good h t)

theorem jet_unique (β b : ℝ) {A : ℝ → Config n → Obs n} (h : A ∈ jets n) :
    ∃! p : ℂ[X], represents p (numerator β b A) := by
  obtain ⟨p,hp⟩ := jet_integral β b h
  exact ⟨p,hp,fun _ hq => rigid hq hp⟩

def extend (β b : ℝ) {A : ℝ → Config n → Obs n} (h : A ∈ jets n) : ℂ[X] :=
  Classical.choose (jet_integral β b h)

theorem extend_real (β b : ℝ) {A : ℝ → Config n → Obs n} (h : A ∈ jets n) (t : ℝ) :
    (extend β b h).eval (t : ℂ) = numerator β b A t :=
  Classical.choose_spec (jet_integral β b h) t

theorem extend_only (β b : ℝ) {A : ℝ → Config n → Obs n} (h : A ∈ jets n)
    {p : ℂ[X]} (hp : represents p (numerator β b A)) : p = extend β b h :=
  rigid hp (extend_real β b h)

#print axioms OrderedMass.numerator
#print axioms OrderedMass.jet_berezin
#print axioms OrderedMass.jet_integral
#print axioms OrderedMass.jet_unique
#print axioms OrderedMass.extend
#print axioms OrderedMass.extend_real
#print axioms OrderedMass.extend_only

end OrderedMass
end
