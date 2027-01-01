import TargetContactJets.Coefficients

/-! Add or conjugate a finite number of smooth sector functions under the exact truncated Taylor operator. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
open scoped ComplexConjugate
theorem jet_add (h : ℤ) {f g : Chart m → ℂ}
    (u : ContDiff ℝ ∞ f) (v : ContDiff ℝ ∞ g) (p : Chart m) :
    jet h (fun q => f q + g q) p = jet h f p + jet h g p := by
  unfold jet through
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := iteratedFDeriv_add_apply (x:=0)
    (contDiff_infty.mp u i).contDiffAt (contDiff_infty.mp v i).contDiffAt
  dsimp only
  rw [show (fun q => f q + g q) = f+g from rfl,e]
  exact add_div _ _ _

theorem jet_zero (h : ℤ) (p : Chart m) : jet h (fun _ => 0) p = 0 := by
  have t := jet_add h (f:=fun _ => 0) (g:=fun _ => 0) contDiff_const contDiff_const p
  simp only [add_zero] at t
  exact add_left_cancel (t.symm.trans (add_zero _).symm)

theorem jet_conjugate (h : ℤ) {f : Chart m → ℂ}
    (u : ContDiff ℝ ∞ f) (p : Chart m) :
    jet h (fun q => conj (f q)) p = conj (jet h f p) := by
  unfold jet through
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left
    (contDiff_infty.mp u i).contDiffAt (x:=0) (i:=i) le_rfl
  dsimp only
  rw [show (fun q => conj (f q)) = Complex.conjCLE.toContinuousLinearMap ∘ f from rfl,
    e,map_div₀,map_natCast]
  rfl

theorem jet_congr (h : ℤ) {f g : Chart m → ℂ} (u : ContDiff ℝ ∞ f)
    (v : ContDiff ℝ ∞ g) (p : Chart m)
    (e : ∀ᶠ t : ℝ in 𝓝 0, f (t • p) = g (t • p)) :
    jet h f p = jet h g p := by
  rw [along h u,along h v]
  have r : (f ∘ ray p) =ᶠ[𝓝 (0:ℝ)] g ∘ ray p := e
  unfold through coefficient
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun z => z / (i.factorial:ℂ)) (r.iteratedDeriv_eq i)

end
end TargetContactJets

#print axioms TargetContactJets.jet_add
#print axioms TargetContactJets.jet_zero
#print axioms TargetContactJets.jet_conjugate
#print axioms TargetContactJets.jet_congr
