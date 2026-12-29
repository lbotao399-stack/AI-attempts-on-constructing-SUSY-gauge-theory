import CommonRing.MovingSeparation

/-! Use only the finite image of a variation. The ambient algebraic target requires no chosen norm. -/
noncomputable section
open Filter Topology Set
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {D : Type*} {p : Filter D} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [AddCommGroup F] [Module ℂ F]

theorem moving_image {I : Type*} (q : E →ₗ[ℂ] F)
    (L : I → D → F →ₗ[ℂ] ℂ) (l : I → F →ₗ[ℂ] ℂ)
    (hl : ∀ i x, Tendsto (fun n => L i n x) p (𝓝 (l i x)))
    (detect : ∀ x, (∀ i, l i x = 0) → x = 0) (x : D → E)
    (small : ∀ i, Tendsto (fun n => L i n (q (x n))) p (𝓝 0))
    (f : F →ₗ[ℂ] ℂ) : Tendsto (fun n => f (q (x n))) p (𝓝 0) := by
  let B := (Module.finBasis ℂ (LinearMap.range q)).equivFun
  let j := (LinearMap.range q).subtype.comp B.symm.toLinearMap
  let z (n : D) := B (q.rangeRestrict (x n))
  have ej (n) : j (z n) = q (x n) := by
    simp only [j,z,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    rfl
  have sep (w) (h : ∀ i, ((l i).comp j) w = 0) : w = 0 := by
    have he := detect (j w) h
    have hinj : Function.Injective j := Subtype.val_injective.comp B.symm.injective
    exact hinj (he.trans (map_zero j).symm)
  have lim := moving_separation (fun i n => (L i n).comp j) (fun i => (l i).comp j)
    (fun i u => hl i (j u)) sep z (fun i => by simpa only [LinearMap.comp_apply,ej] using small i)
  have ha := ((f.comp j).continuous_of_finiteDimensional.tendsto 0).comp lim
  simpa only [Function.comp_def,LinearMap.comp_apply,ej,map_zero] using ha

#print axioms XuGap.NativeSchwartz.moving_image
end XuGap.NativeSchwartz
