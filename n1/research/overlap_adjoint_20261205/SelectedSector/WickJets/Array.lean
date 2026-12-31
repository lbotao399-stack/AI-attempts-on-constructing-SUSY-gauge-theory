import WickJets.Rate

/-! The finite row uses the sup norm. Passing from component derivatives to a row derivative costs no factor for the number of targets. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : ℕ} {x : E} {A B P Q : ℝ}

theorem priced.pi {I : Type} [Fintype I] (f : E → I → F) (ha : 0 ≤ A) (hp : 0 ≤ P)
    (h : ∀ i, priced K x A P (fun z => f z i)) : priced K x A P f := by
  have d : ContDiff ℝ K f := contDiff_pi.mpr fun i => (h i).1
  refine ⟨d,fun m hm => ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_⟩
  intro v
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hn : (m : WithTop ℕ∞) ≤ K := by exact_mod_cast hm
  let L : (I → F) →L[ℝ] F := ContinuousLinearMap.proj i
  have e : iteratedFDeriv ℝ m (fun w => f w i) x v = iteratedFDeriv ℝ m f x v i := by
    rw [show (fun w => f w i) = L ∘ f from rfl,L.iteratedFDeriv_comp_left d.contDiffAt hn]
    rfl
  rw [← e]
  exact (ContinuousMultilinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right ((h i).2 _ hm) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

end
end XuGap.WickJets
#print axioms XuGap.WickJets.priced.pi
