import TargetGradedClusters.ProductTransfer
import TargetPlaneJets.Families
import TargetPlaneJets.Gradient

/-! Compactly supported tests admit arbitrary smooth multipliers, including families with no growth restrictions outside the support. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open TargetGradedClusters
variable {d r : ℕ}
variable (χ : Test d) (hc : HasCompactSupport ⇑χ)

def dress (g : Chart d → ℂ) (h : ContDiff ℝ ∞ g) : Test d :=
  HasCompactSupport.toSchwartzMap (hc.mul_right (f' := g)) ((χ.smooth ⊤).mul h)

theorem dress_apply (g : Chart d → ℂ) (h : ContDiff ℝ ∞ g) (x : Chart d) :
    dress χ hc g h x = χ x * g x := rfl

theorem dress_support (g : Chart d → ℂ) (h : ContDiff ℝ ∞ g) :
    tsupport ⇑(dress χ hc g h) ⊆ tsupport ⇑χ := by
  apply closure_mono
  intro x hx
  exact fun e => hx (by simp [dress_apply,e])

theorem dress_continuous {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    (g : P → Chart d → ℂ) (h : ∀ p, ContDiff ℝ ∞ (g p))
    (s : ContDiff ℝ ∞ (Function.uncurry g)) :
    Continuous (fun t => dress χ hc (g t) (h t)) := by
  refine test_continuous hc _ ?_ (fun p => dress_support χ hc _ _)
  exact ((χ.smooth ⊤).comp contDiff_snd).mul s

theorem dress_fit {a : Chart d} {δ : ℝ} (f : Fits a δ χ)
    (g : Chart d → ℂ) (h : ContDiff ℝ ∞ g) :
    Fits a δ (dress χ hc g h) := by
  refine ⟨(dress_support χ hc g h).trans f.1,?_⟩
  intro x hx
  exact f.2 x (fun e => hx (by simp [dress_apply,e]))

end
end TargetPlaneJets

#print axioms TargetPlaneJets.dress
#print axioms TargetPlaneJets.dress_apply
#print axioms TargetPlaneJets.dress_support
#print axioms TargetPlaneJets.dress_continuous
#print axioms TargetPlaneJets.dress_fit
