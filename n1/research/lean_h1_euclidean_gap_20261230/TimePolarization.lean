import OrbitNull

/-!
# Complex polarization of diagonal decay

No self-adjointness or uniformity in the vector is assumed.
-/
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem mixed_decay {l : Filter T} (V : T → (H →L[ℂ] H))
    (d : ∀ x : H, Tendsto (fun t => ⟪x,V t x⟫_ℂ) l (𝓝 0)) (x y : H) :
    Tendsto (fun t => ⟪x,V t y⟫_ℂ) l (𝓝 0) := by
  have c (v : H) : Tendsto (fun t => ⟪V t v,v⟫_ℂ) l (𝓝 0) := by
    have tmp := (d v).star
    simpa only [map_zero,← starRingEnd_apply,inner_conj_symm] using tmp
  have k := ((((c (x+y)).sub (c (x-y))).add
    ((c (x+Complex.I • y)).const_mul Complex.I)).sub
    ((c (x-Complex.I • y)).const_mul Complex.I)).div_const 4
  have r : Tendsto (fun t => ⟪V t y,x⟫_ℂ) l (𝓝 0) := by
    simp only [sub_zero, mul_zero, add_zero, zero_div] at k
    refine k.congr' (.of_forall fun t => ?_)
    exact (inner_map_polarization (V t).toLinearMap x y).symm
  have z := r.star
  simpa only [map_zero,← starRingEnd_apply,inner_conj_symm] using z

#print axioms XuGap.mixed_decay
end XuGap
