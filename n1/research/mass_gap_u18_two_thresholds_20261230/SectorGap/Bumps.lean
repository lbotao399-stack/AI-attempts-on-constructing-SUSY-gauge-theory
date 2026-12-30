import LatticeGap.Limit
import GoT.Compat
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Positive approximate identities on ordered support boxes

The width is sent to zero last, after both lattice limits. A separate
normalized positive bump is used in each coordinate of the product.
No point operator or sector enters the definition of the reading.
-/

noncomputable section
open scoped Topology SchwartzMap
open Filter MeasureTheory Function GoT LatticeGap

namespace SectorGap.Profiles

variable {k : ℕ}

def width (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

def bump (n : ℕ) (x : E4) : ContDiffBump x :=
  ⟨width n / 2, width n, half_pos (width_pos n), half_lt_self (width_pos n)⟩

def test (n : ℕ) (x : E4) : Test :=
  let f := bump n x
  let c : HasCompactSupport (fun y => ((f.normed volume y : ℝ) : ℂ)) :=
    (f.hasCompactSupport_normed (μ := volume)).comp_left (g := Complex.ofReal) (by simp)
  c.toSchwartzMap (Complex.ofRealCLM.contDiff.comp (f.contDiff_normed (n := ⊤)))

def prod (x : Fin k → E4) (n : ℕ) (y : Fin k → E4) : ℝ :=
  ∏ i, (bump n (x i)).normed volume (y i)

theorem nonneg (x : Fin k → E4) (n : ℕ) (y : Fin k → E4) : 0 ≤ prod x n y :=
  Finset.prod_nonneg fun _ _ => ContDiffBump.nonneg_normed _ _

theorem integrable (x : Fin k → E4) (n : ℕ) : Integrable (prod x n) :=
  Integrable.fintype_prod (fun i => (bump n (x i)).integrable_normed)

theorem unit (x : Fin k → E4) (n : ℕ) : ∫ y, prod x n y = 1 := by
  unfold prod
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (ι := Fin k) (E := fun _ => E4)
    (fun i => (bump n (x i)).normed volume)]
  simp [ContDiffBump.integral_normed]

theorem product (x : Fin k → E4) (n : ℕ) (y : Fin k → E4) :
    (∏ j, test n (x j) (y j)) = (prod x n y : ℂ) := by
  rw [prod,Complex.ofReal_prod]
  rfl

theorem small {y x : E4} {n : ℕ} (h : y ∈ tsupport (test n x)) : dist y x ≤ width n := by
  have e : tsupport (test n x) ⊆ tsupport ((bump n x).normed volume) := by
    refine closure_mono fun z hz => ?_
    intro eq
    apply hz
    change (((bump n x).normed volume z : ℝ) : ℂ) = 0
    rw [eq,Complex.ofReal_zero]
  have := e h
  rw [ContDiffBump.tsupport_normed_eq] at this
  exact this

theorem narrow {x : Fin k → E4} {p : (Fin k → E4) → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∀ᶠ n in atTop, ∀ y : Fin k → E4, (∀ i, dist (y i) (x i) ≤ width n) → p y := by
  obtain ⟨δ,hδ,hn⟩ := Metric.eventually_nhds_iff.1 h
  have w : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [w.eventually_lt_const hδ] with n hn' y hy
  exact hn (((dist_pi_le_iff (width_pos n).le).2 hy).trans_lt hn')

theorem time {x : Fin k → E4} (h : ∀ i j, i < j → x i 0 < x j 0) :
    ∀ᶠ n in atTop, TimeOrdered (test n ∘ x) := by
  have ord : ∀ᶠ y : Fin k → E4 in 𝓝 x, ∀ i j, i < j → y i 0 < y j 0 := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases ij : i < j
    · have h1 : ContinuousAt (fun y : Fin k → E4 => y i 0) x :=
        ((EuclideanSpace.proj 0 : E4 →L[ℝ] ℝ).continuous.comp (continuous_apply i)).continuousAt
      have h2 : ContinuousAt (fun y : Fin k → E4 => y j 0) x :=
        ((EuclideanSpace.proj 0 : E4 →L[ℝ] ℝ).continuous.comp (continuous_apply j)).continuousAt
      exact (h1.eventually_lt h2 (h i j ij)).mono fun _ l _ => l
    exact Eventually.of_forall fun _ l => absurd l ij
  filter_upwards [narrow ord] with n hn
  refine ⟨fun i => ?_, fun i j ij u hu v hv => ?_⟩
  · exact HasCompactSupport.intro (isCompact_closedBall (x i) (width n))
      fun y hy => by_contra fun a => hy (small (subset_tsupport _ a))
  · have a := hn (update (update x i u) j v) (fun z => ?_) i j ij
    · simpa only [update_of_ne ij.ne, update_self] using a
    · by_cases zj : z = j
      · subst z; rw [update_self]; exact small hv
      rw [update_of_ne zj]
      by_cases zi : z = i
      · subst z; rw [update_self]; exact small hu
      rw [update_of_ne zi,dist_self]
      exact (width_pos n).le

end SectorGap.Profiles

#print axioms SectorGap.Profiles.unit
#print axioms SectorGap.Profiles.time
