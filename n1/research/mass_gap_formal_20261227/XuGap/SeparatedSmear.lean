import XuGap.SeparatedChart

/-!
# Recover every compact separated smearing from a single normalized pair
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} {l : Filter ι} {k : ι → V × V → ℂ}

theorem FlatAway.compact (f : FlatAway l k) (h : 1 < Module.rank ℝ V)
    {z : V × V} (a : z ∈ offDiagonal V) {s : Set (V × V)}
    (c : IsCompact s) (d : s ⊆ offDiagonal V) :
    ∀ᶠ i in l, ∀ x ∈ s, k i x = k i z := by
  have p (x : V × V) (hx : x ∈ s) :
      ∃ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ w ∈ U, k i w = k i z := by
    obtain ⟨U,u,e⟩ := f.near (d hx)
    refine ⟨U,u,?_⟩
    filter_upwards [e,f.pair h (d hx) a] with i hi eq
    exact fun w hw => (hi w hw).trans eq
  choose U u e using p
  obtain ⟨t,ht⟩ := c.elim_nhds_subcover' U u
  have r : ∀ᶠ i in l, ∀ y : t, ∀ w ∈ U y.val y.val.property, k i w = k i z :=
    eventually_all.mpr fun y => e _ y.val.property
  filter_upwards [r] with i hi
  intro x hx
  obtain ⟨y,hy⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨b,hb⟩ := mem_iUnion.mp hy
  exact hi ⟨y,b⟩ x hb

variable [MeasurableSpace V] {w : ℝ} {u : ℂ}

/-- The convergence here is testing the mollified two-point
distribution. Its unsmoothed point values are never used. -/
structure SeparatedSmear (l : Filter ι) (k : ι → V × V → ℂ) (w : ℝ) (u : ℂ) where
  μ : Measure (V × V)
  φ : V × V → ℂ
  s : Set (V × V)
  compact : IsCompact s
  separate : s ⊆ offDiagonal V
  support : Function.support φ ⊆ s
  mass : (∫ x, φ x ∂μ) = (w:ℂ)
  reading : Tendsto (fun i => ∫ x, k i x * φ x ∂μ) l (𝓝 u)

variable (R : SeparatedSmear l k w u)

include R in
theorem SeparatedSmear.constant (f : FlatAway l k) (h : 1 < Module.rank ℝ V)
    {z : V × V} (a : z ∈ offDiagonal V) :
    Tendsto (fun i => k i z * (w:ℂ)) l (𝓝 u) := by
  apply R.reading.congr'
  filter_upwards [f.compact h a R.compact R.separate] with i hi
  rw [← R.mass,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases e : R.φ x = 0
  · simp [e]
  · rw [hi x (R.support e)]

include R in
theorem SeparatedSmear.normalized [l.NeBot] (f : FlatAway l k) (h : 1 < Module.rank ℝ V)
    (b : 0 < w) {v : ℂ} (Q : SeparatedSmear l k 1 v) : v = u / (w:ℂ) := by
  obtain ⟨z,a⟩ := (offDiagonal_connected h).nonempty
  have t : Tendsto (fun i => k i z) l (𝓝 v) := by
    simpa using Q.constant f h a
  exact (eq_div_iff (Complex.ofReal_ne_zero.mpr b.ne')).mpr
    (tendsto_nhds_unique (t.mul_const _) (R.constant f h a))


#print axioms XuGap.FlatAway.compact
#print axioms XuGap.SeparatedSmear.constant
#print axioms XuGap.SeparatedSmear.normalized

end XuGap
