import OsQuotient

/-!
# Strong continuity of contractions from continuity on the generating words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {W Y H : Type} [TopologicalSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {q : (W →₀ ℂ) →ₗ[ℂ] H}

theorem on_span (d : DenseRange q) {F G : H →L[ℂ] H}
    (e : ∀ w, F (q (atom w)) = G (q (atom w))) : F = G := by
  apply ContinuousLinearMap.ext_on (total q d)
  rintro _ ⟨w,rfl⟩
  exact e w

theorem strong (d : DenseRange q) (F : Y → H →L[ℂ] H) (n : ∀ t, ‖F t‖ ≤ 1)
    (e : ∀ w, Continuous (fun t => F t (q (atom w)))) (z : H) :
    Continuous (fun t => F t z) := by
  have p (u) : Continuous (fun t => F t (q u)) := by
    induction u using generate with
    | zero => simp only [map_zero];exact continuous_const
    | add u v a b => simp only [map_add];exact a.add b
    | scale c u a => simp only [map_smul];exact continuous_const.smul a
    | single w => exact e w
  have j : Continuous (fun x : Y × H => F x.1 x.2) := by
    refine continuous_prod_of_dense_continuous_lipschitzWith' _ 1 d ?_ ?_
    · intro t
      exact (F t).lipschitz.weaken (show ‖F t‖₊ ≤ 1 from n t)
    · rintro _ ⟨u,rfl⟩
      exact p u
  exact j.comp (continuous_id.prodMk continuous_const)

theorem continuous_vectors (f : Y → H)
    (a : Continuous (fun t => ⟪f t,f t⟫_ℂ))
    (b : ∀ y, Continuous (fun t => ⟪f t,f y⟫_ℂ)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have c : Continuous (fun t => ‖f t - f y‖ ^ 2) := by
    simp only [norm_sub_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact ((Complex.continuous_re.comp a).sub
      (continuous_const.mul (Complex.continuous_re.comp (b y)))).add continuous_const
  have d := Real.continuous_sqrt.comp c
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have r : Continuous (fun t => ‖f t - f y‖) := by
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using d
  simpa using r.continuousAt (x := y) |>.tendsto

#print axioms OsReflection.on_span
#print axioms OsReflection.strong
#print axioms OsReflection.continuous_vectors
end OsReflection
