import XuGap.MagneticPatch

/-!
# Strict positivity through cutoff and then physical-period limits
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

open Matrix
open scoped ComplexOrder Matrix

variable {X K : Type*} [MeasurableSpace X] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

variable [TopologicalSpace X] {S : MagneticScales} {T : SmoothPair X K} {u ξP : ℂ}

/-- The auxiliary side S.period is fixed. The selected cutoff
filter may vary with the larger physical period. No convergence
of individual compensated integrals is needed. -/
structure MagneticLimit (S : MagneticScales) (T : SmoothPair X K) (u : ℂ) where
  periods : Filter ℕ
  large : periods.NeBot
  unbounded : periods ≤ atTop
  cutoff : ℕ → Filter ℕ
  deep : ∀ i, (cutoff i).NeBot
  refining : ∀ i, cutoff i ≤ atTop
  Z : ℕ → ℕ → ℝ
  pair : ℕ → ℕ → ℝ
  patches : ∀ᶠ i in periods, ∀ᶠ n in cutoff i,
    Nonempty (MagneticPatch S T (Z i n) (pair i n))
  finite : ℕ → ℝ
  inner_limit : ∀ᶠ i in periods, Tendsto (fun n => pair i n / Z i n)
    (cutoff i) (𝓝 (finite i))
  outer_limit : Tendsto (fun i => (finite i:ℂ)) periods (𝓝 u)
  integrable_f : Integrable T.f T.μ
  integrable_g : Integrable T.g T.μ

variable (M : MagneticLimit S T u)

theorem MagneticLimit.inner_lower :
    ∀ᶠ i in M.periods, S.numerator T / S.upper ≤ M.finite i := by
  filter_upwards [M.patches,M.inner_limit] with i h e
  letI := M.deep i
  apply ge_of_tendsto e
  filter_upwards [h] with n hn
  exact hn.some.ratio

include M in
theorem MagneticLimit.outer_lower : S.numerator T / S.upper ≤ u.re ∧ u.im = 0 := by
  letI := M.large
  constructor
  · exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp M.outer_limit) M.inner_lower
  · exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp M.outer_limit)
      (show Tendsto (fun _ : ℕ => (0:ℝ)) M.periods (𝓝 0) from tendsto_const_nhds)

include M in
theorem MagneticLimit.separated_lower (h : u = ξP * (S.profiles T:ℂ)) :
    S.numerator T / (S.upper * S.profiles T) ≤ ξP.re ∧ ξP.im = 0 := by
  have p := S.profiles_pos T M.integrable_f M.integrable_g
  obtain ⟨e,b⟩ := M.outer_lower
  rw [h] at e b
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_add,sub_zero] at e b
  exact ⟨by rwa [div_mul_eq_div_div,div_le_iff₀ p],(mul_eq_zero.mp b).resolve_right p.ne'⟩

include M in
theorem MagneticLimit.positive (h : u = ξP * (S.profiles T:ℂ)) : 0 < ξP := by
  have e := M.separated_lower h
  exact Complex.pos_iff.mpr ⟨lt_of_lt_of_le
    (div_pos (S.numerator_pos T) (mul_pos S.hu (S.profiles_pos T M.integrable_f M.integrable_g)))
    e.1,e.2.symm⟩


#print axioms XuGap.MagneticLimit.inner_lower
#print axioms XuGap.MagneticLimit.outer_lower
#print axioms XuGap.MagneticLimit.separated_lower
#print axioms XuGap.MagneticLimit.positive

end XuGap
