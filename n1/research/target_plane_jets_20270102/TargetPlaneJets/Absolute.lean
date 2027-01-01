import TargetPlaneJets.Uniform

/-! Every fixed momentum derivative, including the empty one, has a summable sequence of absolute values. The gradients have a common summable majorant on a momentum ball. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open TargetGradedClusters
variable {d r : ℕ}
variable (χ : Test d) (hc : HasCompactSupport ⇑χ)
  {b : Fin r → Chart d → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i))
open Step16Joint
variable {a : Chart d} {δ : ℝ}
variable {T : Trans r → Test d →L[ℂ] ℂ}
variable (s : Fits a δ χ) (q : Prices a δ T)
def series (T : Trans r → Test d →L[ℂ] ℂ) (l : List (Fin r)) (p : Chart r) :=
  ∑' z, term χ hc hb T l z p

include s q in
theorem finite_price (l : List (Fin r)) (p : Chart r) :
    Summable (fun z => term χ hc hb T l z p) := by
  obtain ⟨C,_,h⟩ := envelope χ hc hb s q l ‖p‖
  exact Summable.of_norm_bounded ((relative r).1.mul_left C) fun z => h z p le_rfl

def slopes (T : Trans r → Test d →L[ℂ] ℂ) (l : List (Fin r)) (z : Trans r) (p : Chart r) :=
  gradient fun i => term χ hc hb T (i::l) z p

include s q in
theorem slope_sum (l : List (Fin r)) (p : Chart r) :
    HasSum (fun z => slopes χ hc hb T l z p)
      (gradient (fun i => series χ hc hb T (i::l) p)) := by
  have d (i : Fin r) := (finite_price χ hc hb s q (i::l) p).hasSum.smul_const (coordinate i)
  exact hasSum_sum fun i _ => d i

include s q in
theorem upper (l : List (Fin r)) (R : ℝ) :
    ∃ U : Trans r → ℝ, Summable U ∧ ∀ z p, ‖p‖ ≤ R → ‖slopes χ hc hb T l z p‖ ≤ U z := by
  choose B _ h using fun i : Fin r => envelope χ hc hb s q (i::l) R
  refine ⟨fun z => (∑ i, B i)*summand r z,(relative r).1.mul_left _,?_⟩
  intro z p t
  dsimp only
  rw [Finset.sum_mul]
  exact (gradient_norm _).trans (Finset.sum_le_sum fun i _ => h i z p t)

end
end TargetPlaneJets

#print axioms TargetPlaneJets.series
#print axioms TargetPlaneJets.finite_price
#print axioms TargetPlaneJets.slopes
#print axioms TargetPlaneJets.slope_sum
#print axioms TargetPlaneJets.upper
