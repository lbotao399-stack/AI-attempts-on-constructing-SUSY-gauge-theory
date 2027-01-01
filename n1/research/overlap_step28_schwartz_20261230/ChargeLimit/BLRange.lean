import ChargeLimit.BLParts

/-! The finite weighted Poisson equation, with constants as the only nullspace on a connected grid. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Grid

variable {I Ω : Type} {G : Grid I Ω} {i j : I} {x y : Ω} {f g u : Ω → ℝ}
variable {a : I → Ω → ℝ} {w : Ω → ℝ}
variable [Fintype I] [Fintype Ω]

lemma Rates.flat (h : G.Rates w a) (hu : G.generator a u = 0) : ∀ i x, G.D i u x = 0 := by
  have he : ∑ i, ∑ x, w (G.step i x) * G.D i u x ^ 2 = 0 := by
    have hg := h.apply u u
    rw [hu] at hg
    simpa [form,pairing,sq,mul_assoc] using hg.symm
  intro i x
  have hp (j : I) (y : Ω) := mul_nonneg (h.weight (G.step j y)).le (sq_nonneg (G.D j u y))
  have hv := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Finset.sum_nonneg (fun y _ => hp j y))).mp he i (Finset.mem_univ _)
  have hw := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hp i y)).mp hv x (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hw).resolve_left (h.weight _).ne')

lemma Rates.no_chain (h : G.Rates w a) (hu : G.generator a (G.generator a u) = 0) :
    G.generator a u = 0 := by
  have he := h.symmetric (G.generator a u) u
  rw [hu] at he
  simp only [pairing,Pi.zero_apply,mul_zero,Finset.sum_const_zero,mul_assoc,← sq] at he
  funext x
  have hx := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => mul_nonneg (h.weight y).le (sq_nonneg (G.generator a u y)))).mp he x (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left (h.weight _).ne')

theorem Rates.poisson (h : G.Rates w a) (hc : G.Connected) (f : Ω → ℝ) :
    ∃ u : Ω → ℝ, ∃ b : ℝ, ∀ x, G.generator a u x = f x - b := by
  let T := G.generator a
  let R := LinearMap.range T
  let S : R →ₗ[ℝ] R := T.rangeRestrict.comp R.subtype
  have hi : Function.Injective S := by
    intro v z hv
    have he : T (v.val - z.val) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact congrArg Subtype.val hv
    obtain ⟨x,hx⟩ := LinearMap.mem_range.mp (R.sub_mem v.property z.property)
    rw [← hx] at he
    exact Subtype.ext (sub_eq_zero.mp (hx.symm.trans (h.no_chain he)))
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective.mp hi) (T.rangeRestrict f)
  obtain ⟨u,hu⟩ := LinearMap.mem_range.mp v.property
  have hk : T (f - T u) = 0 := by
    rw [map_sub,hu,sub_eq_zero]
    exact (congrArg Subtype.val hv).symm
  obtain ⟨b,hb⟩ := hc _ (h.flat hk)
  refine ⟨u,b,fun x => ?_⟩
  change T u x = f x - b
  rw [← hb x,Pi.sub_apply,sub_sub_cancel]

end ChargeLimit.Brascamp.Grid
