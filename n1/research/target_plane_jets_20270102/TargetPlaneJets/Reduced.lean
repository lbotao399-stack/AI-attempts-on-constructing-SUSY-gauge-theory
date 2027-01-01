import TargetPlaneJets.Sizes

/-! Separate the translating plane-wave phase and divide each polynomial coordinate by one common geometric scale. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open TargetGradedClusters
variable {d r : ℕ}
variable (χ : Test d) (hc : HasCompactSupport ⇑χ)
  {b : Fin r → Chart d → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i))
abbrev Parameters (r : ℕ) := Chart r × ℝ × Chart r

def profile (b : Fin r → Chart d → ℝ) (l : List (Fin r)) (t : Parameters r)
    (x : Chart d) : ℂ :=
  factor (fun i y => t.1 i + t.2.1 * b i y) l x * Complex.exp (exponent b t.2.2 x)

include hb in
theorem profile_smooth (l : List (Fin r)) :
    ContDiff ℝ ∞ (Function.uncurry (profile b l)) := by
  let f : Parameters r → Fin r → Chart d → ℝ :=
    fun t i x => t.1 i + t.2.1 * b i x
  have u (i) : ContDiff ℝ ∞ (fun z : Parameters r × Chart d => f z.1 i z.2) := by
    unfold f
    have a := hb i
    fun_prop
  have v : ContDiff ℝ ∞ (fun t : Parameters r => t.2.2) := by fun_prop
  exact (factor_smooth u l).mul (exponent_smooth (b:=fun _ => b)
    (fun i => (hb i).comp contDiff_snd) v).cexp

def core (l : List (Fin r)) (t : Parameters r) : Test d :=
  dress χ hc _ (section_smooth (g:=profile b l) (profile_smooth hb l) t)

theorem core_cont (l : List (Fin r)) :
    Continuous (core χ hc hb l) :=
  dress_continuous χ hc _ _ (profile_smooth hb l)

theorem core_fit {a : Chart d} {δ : ℝ} (h : Fits a δ χ)
    (l : List (Fin r)) (t : Parameters r) : Fits a δ (core χ hc hb l t) :=
  dress_fit χ hc h _ _

end
end TargetPlaneJets

#print axioms TargetPlaneJets.Parameters
#print axioms TargetPlaneJets.profile
#print axioms TargetPlaneJets.profile_smooth
#print axioms TargetPlaneJets.core
#print axioms TargetPlaneJets.core_cont
#print axioms TargetPlaneJets.core_fit
