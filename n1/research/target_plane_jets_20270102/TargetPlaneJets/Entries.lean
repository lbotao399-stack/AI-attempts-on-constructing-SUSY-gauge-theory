import TargetPlaneJets.SumDerivative

/-! All ordered entries of the iterated Fréchet derivative are absolutely convergent moment sums, at every momentum. -/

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
def unitAxis (i : Fin r) : Chart r := Pi.single i 1

theorem gradient_axis (v : Fin r → ℂ) (i : Fin r) :
    gradient v (unitAxis i) = v i := by
  rw [gradient_apply, Finset.sum_eq_single i]
  · simp [unitAxis]
  · intro j _ h
    simp [unitAxis,h]
  · simp

include s q in
theorem axis_derivative (l : List (Fin r)) (i : Fin r) :
    (ContinuousLinearMap.apply ℝ ℂ (unitAxis i)) ∘ fderiv ℝ (series χ hc hb T l) =
       series χ hc hb T (i::l) := by
  funext p
  simp only [Function.comp_apply,ContinuousLinearMap.apply_apply,
    (sum_derivative χ hc hb s q l p).fderiv, gradient_axis]

include s q in
theorem entries (l : List (Fin r)) (p : Chart r) {k : ℕ} (v : Fin k → Fin r) :
    iteratedFDeriv ℝ k (series χ hc hb T l) p (fun j => unitAxis (v j)) =
      series χ hc hb T (List.ofFn v ++ l) p := by
  induction k generalizing l with
  | zero => rw [iteratedFDeriv_zero_apply]; simp
  | succ k ih =>
    rw [iteratedFDeriv_succ_apply_right]
    have sm : ContDiff ℝ ∞ (fderiv ℝ (series χ hc hb T l)) :=
      (continuous_jets χ hc hb s q l).fderiv_right (by simp)
    have u := (ContinuousLinearMap.apply ℝ ℂ (unitAxis (v (Fin.last k)))).iteratedFDeriv_comp_left
      (sm.contDiffAt (x:=p)) (i:=k) (WithTop.coe_le_coe.mpr (show (k:ℕ∞) ≤ ⊤ from le_top))
    rw [axis_derivative χ hc hb s q] at u
    have u' := congrArg (fun A => A (fun j : Fin k => unitAxis (v j.castSucc))) u
    rw [List.ofFn_succ' v,List.concat_eq_append,List.append_assoc,List.singleton_append]
    exact u'.symm.trans (ih (v (Fin.last k)::l) fun j => v j.castSucc)

end
end TargetPlaneJets

#print axioms TargetPlaneJets.unitAxis
#print axioms TargetPlaneJets.gradient_axis
#print axioms TargetPlaneJets.axis_derivative
#print axioms TargetPlaneJets.entries
