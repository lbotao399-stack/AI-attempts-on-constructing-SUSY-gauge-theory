import XuGap.LocalEffect

/-!
# Uniform separation in changing units, Xu D.3

K is fixed before either the localization radius or the test accuracy.
The adjoint estimate may start arbitrarily far out for each fixed test.
The family of Hilbert space cutoffs need not be constant.
-/
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {ι : Type*}

/-- An unbounded compact smear on the unit band. -/
structure CompactColumn (P : H →L[ℂ] H) (Ω : H) (Λ : LocalTests H) where
  graph : FieldGraph H
  localGraph : graph.Affiliated Λ
  B : H →L[ℂ] H
  z : H
  column : ∀ v, graph.Rel (P v) (B v)
  vacuum : graph.Dual Ω z

variable {P D : H →L[ℂ] H} {Ω : H} {Λ : LocalTests H}

theorem CompactColumn.bound (a : CompactColumn P Ω Λ) (p : OrthogonalBand P)
    {δ ρ t r K : ℝ} (s : SmallBall P Ω Λ ρ) (ht : 0 < t) (hr : 0 < r)
    (hl : ρ ≤ r^2 / 2) (hz : ‖a.z‖ ≤ t * (r/2))
    (hb : ‖a.B‖ ≤ K) (hd : ‖D - P.comp a.B‖ ≤ δ) :
    ‖D‖ ≤ δ + (t + r * K) := by
  have hu := pow_le_pow_left₀ (div_nonneg (norm_nonneg a.z) ht.le)
    ((div_le_iff₀' ht).mpr hz) 2
  have he : ρ + (‖a.z‖ / t)^2 ≤ r^2 := by nlinarith [sq_nonneg r]
  exact (sub_le_iff_le_add.mp (norm_sub_norm_le D (P.comp a.B))).trans
    (add_le_add hd ((FieldGraph.separate a.localGraph p s a.vacuum ht hr.le he a.B
      a.column).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hr.le))))

/-- Pointwise uniform in the local algebra, even if the algebra varies with i. -/
def UniformBall (F : Filter ι) (P : ι → H →L[ℂ] H)
    (Ω : H) (Λ : ι → ℝ → LocalTests H) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ᶠ i in F, SmallBall (P i) Ω (Λ i η) (C * η)

/-- Approximation by a fixed short smear for each choice of δ and η.
The same norm bound must work no matter how small the support is. -/
def ShortColumns (F : Filter ι) (P D : ι → H →L[ℂ] H)
    (Ω : H) (Λ : ι → ℝ → LocalTests H) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ δ η : ℝ, 0 < δ → δ ≤ 1 → 0 < η → η ≤ 1 →
    ∀ σ : ℝ, 0 < σ → ∀ᶠ i in F, ∃ a : CompactColumn (P i) Ω (Λ i η),
      ‖D i - (P i).comp a.B‖ ≤ δ ∧ ‖a.B‖ ≤ K ∧ ‖a.z‖ ≤ σ

theorem uniform_separation {F : Filter ι} {P D : ι → H →L[ℂ] H}
    {Λ : ι → ℝ → LocalTests H} (p : ∀ᶠ i in F, OrthogonalBand (P i))
    (small : UniformBall F P Ω Λ) (short : ShortColumns F P D Ω Λ) :
    Tendsto D F (𝓝 0) := by
  obtain ⟨C,hC,hs⟩ := small
  obtain ⟨K,hK,hb⟩ := short
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let t := min (ε / 4) 1
  have ht : 0 < t := lt_min (by positivity) one_pos
  have ht' : t ≤ ε / 4 := min_le_left _ _
  let r := t / (1 + K)
  have hr : 0 < r := div_pos ht (by positivity)
  have hr' : r * (1 + K) = t := div_mul_cancel₀ _ (by positivity)
  let η := min (r^2 / 2 / (1+C)) 1
  have hη : 0 < η := lt_min (by positivity) one_pos
  have hη' : η * (1+C) ≤ r^2 / 2 :=
    (le_div_iff₀ (by positivity : 0 < 1+C)).mp (min_le_left _ _)
  have hl : C * η ≤ r^2 / 2 := by nlinarith
  filter_upwards [p, hs η hη (min_le_right _ _),
    hb t η ht (min_le_right _ _) hη (min_le_right _ _) (t * (r/2)) (by positivity)]
    with i pi si hi
  obtain ⟨a,ha,hk,hz⟩ := hi
  rw [dist_zero_right]
  exact (a.bound pi si ht hr hl hz hk ha).trans_lt (by nlinarith)

#print axioms XuGap.CompactColumn.bound
#print axioms XuGap.uniform_separation

end XuGap
