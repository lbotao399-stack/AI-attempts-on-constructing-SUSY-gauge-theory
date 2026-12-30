import ToVJClaim

/-! Translating one profile gives local averaging at every interior time. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords

theorem localize {η : ℕ → ℝ → ℝ} (p : Pulse η) {t s : ℝ} (a : 0 < t) (b : t < s) :
    ∃ (K : Set ℝ) (q : ℕ → ℝ → ℝ), IsCompact K ∧ K ⊆ Ioo 0 s ∧
      OSInsertion.Localized K t q ∧ ∀ᶠ n in atTop, q n = fun x => η n (x-t) := by
  obtain ⟨δ,d,k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ioo_mem_nhds a b)
  obtain ⟨N,m⟩ := eventually_atTop.1 (p.shrink δ d)
  let q := fun n x => η (max n N) (x-t)
  refine ⟨Metric.closedBall t δ,q,isCompact_closedBall _ _,k,
    ⟨Metric.mem_closedBall_self d.le,?_,?_⟩,?_⟩
  · intro n
    refine ⟨(p.smooth _).continuous.comp (continuous_id.sub continuous_const),
      fun y => p.pos _ _,?_,(integral_sub_right_eq_self (μ := volume) (η (max n N)) t).trans
        (p.unit _)⟩
    intro x hx
    rw [Metric.mem_closedBall,Real.dist_eq]
    exact (m (max n N) (le_max_right _ _) _ hx).le
  · intro ε he
    obtain ⟨n,h⟩ := eventually_atTop.1 (p.shrink ε he)
    filter_upwards [eventually_ge_atTop n] with j hj
    intro x hx
    rw [Real.dist_eq]
    exact h (max j N) (hj.trans (le_max_left _ _)) _ hx
  filter_upwards [eventually_ge_atTop N] with j hj
  simp only [q,max_eq_left hj]

#print axioms GapWords.localize
end GapWords
