import XuGap.EuclideanSites

/-!
# A common collision-free radius for every direction and all field slots
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
namespace XuGap


attribute [local instance] sphere_compact
variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P₀ : Separated I V}
    {Q : Fin 4 → Module.End ℂ V} {δ t : ℝ}

abbrev SitePair := Momentum × Momentum

def separatedAt (δ : ℝ) (x : SitePair) := ‖x‖ < δ ∧ x.1 ≠ x.2

theorem relativeSite_norm (t : ℝ) (ω : UnitSphere₃) :
    ‖relativeSite t ω.val‖ = Real.exp (-t)/2 := by
  rw [relativeSite_apply,Prod.norm_def,norm_smul,norm_smul,norm_neg,ω.property,
    Real.norm_eq_abs,abs_of_pos (by positivity),mul_one,max_self]

theorem relativeSite_small (h : Real.exp (-t)/2 < δ) (ω : UnitSphere₃) :
    separatedAt δ (relativeSite t ω.val) :=
  ⟨by rw [relativeSite_norm]; exact h, relativeSite_distinct t ω⟩

theorem eventually_radial (h : 0 < δ) : ∀ᶠ t : ℝ in atTop, Real.exp (-t)/2 < δ := by
  have a := Real.tendsto_exp_neg_atTop_nhds_zero
  have b := a.div_const (2:ℝ)
  rw [zero_div] at b
  exact b.eventually (gt_mem_nhds h)

theorem eventually_separated (h : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, ∀ ω : UnitSphere₃, separatedAt δ (relativeSite t ω.val) :=
  (eventually_radial h).mono fun _ k => relativeSite_small k

#print axioms XuGap.relativeSite_norm
#print axioms XuGap.relativeSite_small
#print axioms XuGap.eventually_radial
#print axioms XuGap.eventually_separated

end XuGap
