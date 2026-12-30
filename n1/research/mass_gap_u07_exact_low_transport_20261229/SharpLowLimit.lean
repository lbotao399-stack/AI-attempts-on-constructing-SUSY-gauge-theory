import XuGap.SharpLowProject
import XuGap.SharpLowVary
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Sharp projectors are Borel, even with moving crossings

For each fixed matrix the continuous approximants eventually agree
exactly on its finite spectrum. The onset can depend on that matrix.
-/

noncomputable section
open LinearMap Set Filter Topology
namespace XuGap.SharpLow

def cut (q : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 (1 - (N:ℝ) * (t - q)))

theorem cut_closed (q : ℝ) (N : ℕ) :
    IsClosed {p : ℝ × ℝ | cut q N p.1 = p.2} := by
  unfold cut
  exact isClosed_eq (by fun_prop) continuous_snd

theorem cut_level (q t : ℝ) :
    ∀ᶠ N : ℕ in atTop, cut q N t = if t ≤ q then 1 else 0 := by
  by_cases h : t ≤ q
  · refine Eventually.of_forall fun N => ?_
    have h1 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) N)
      (sub_nonpos.mpr h)
    rw [cut,if_pos h,min_eq_left (by linarith),max_eq_right zero_le_one]
  · obtain ⟨k,hk⟩ := exists_nat_gt (1 / (t - q))
    filter_upwards [eventually_ge_atTop k] with N hN
    have h1 : 1 ≤ (N:ℝ) * (t - q) :=
      (div_le_iff₀ (sub_pos.mpr (lt_of_not_ge h))).mp
        (hk.le.trans (Nat.cast_le.mpr hN))
    rw [cut,if_neg h,max_eq_left (le_trans (min_le_right _ _) (sub_nonpos.mpr h1))]

variable {Ω E ι : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]

theorem cut_eventually (b : OrthonormalBasis ι ℂ E) (e : ι → ℝ) (q : ℝ) :
    ∀ᶠ N : ℕ in atTop, multiplier b e (cut q N) = project b e q := by
  have he : ∀ᶠ N : ℕ in atTop, ∀ i, cut q N (e i) = if e i ≤ q then 1 else 0 :=
    eventually_all.mpr (fun i => cut_level q (e i))
  filter_upwards [he] with N hN
  apply LinearMap.ext
  intro x
  apply b.repr.injective
  apply PiLp.ext
  intro i
  rw [project,coordinate,coordinate,hN]

variable [FiniteDimensional ℂ E]
    (b : Ω → OrthonormalBasis ι ℂ E) (e : Ω → ι → ℝ)
    {A : Ω → E →ₗ[ℂ] E} (ha : ∀ ω, (A ω).IsSymmetric)
    (he : ∀ ω i, A ω (b ω i) = (e ω i : ℂ) • b ω i)

include ha he in
theorem Borel.sharp (q : ℝ) (hm : Borel A) :
    Borel (fun ω => project (b ω) (e ω) q) := by
  haveI := operator_proper E E
  have hN (N : ℕ) := Borel.spectral b e ha he (cut_closed q N) hm
  unfold Borel at hN ⊢
  refine measurable_of_tendsto_metrizable hN (tendsto_pi_nhds.mpr ?_)
  intro ω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [cut_eventually (b ω) (e ω) q] with N h
  exact congrArg LinearMap.toContinuousLinearMap h.symm

#print axioms XuGap.SharpLow.cut
#print axioms XuGap.SharpLow.cut_closed
#print axioms XuGap.SharpLow.cut_level
#print axioms XuGap.SharpLow.cut_eventually
#print axioms XuGap.SharpLow.Borel.sharp

end XuGap.SharpLow
