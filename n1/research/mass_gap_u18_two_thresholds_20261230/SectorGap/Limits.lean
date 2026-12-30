import LatticeDag.XiKernel
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Recover the ordered point values from a selection alone

The width is sent to zero last, after both lattice limits. A separate
normalized positive bump is used in each coordinate of the product.
No point operator or sector enters the definition of the reading.
-/

noncomputable section
open scoped Topology SchwartzMap
open Filter MeasureTheory Function GoT LatticeGap LatticeDag.FieldNodes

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
    · have h1 : ContinuousAt (fun y : Fin k → E4 => y i 0) x := by fun_prop
      have h2 : ContinuousAt (fun y : Fin k → E4 => y j 0) x := by fun_prop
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

abbrev Table := ∀ k : ℕ, (Fin k → E4) → (Fin k → Label) → ℂ

def evaluate (G : Points) : Table := fun k x V => G k x V

/-- The indicated values use only the Schwinger limits of fixed,
ordered products. Only strictly time-ordered x will be used. -/
def fromBoxes (S : Schwinger) : Table :=
  fun k x V => limUnder atTop (fun n => S k V (test n ∘ x))

variable {S : Schwinger} {G : Points} {o : Ops} {x : Fin k → E4}

theorem value (p : PointClauses S G o) (h : ∀ i j, i < j → x i 0 < x j 0) (V : Fin k → Label) :
    Tendsto (fun n => S k V (test n ∘ x)) atTop (𝓝 (G k x V)) := by
  have inj : Injective x := by
    intro i j e
    by_contra ne
    rcases lt_or_gt_of_ne ne with l | l
    · have := h i j l; rw [e] at this; exact lt_irrefl _ this
    · have := h j i l; rw [e] at this; exact lt_irrefl _ this
  have c : ContinuousAt (fun y => G k y V) x :=
    (p.smooth k V).continuousOn.continuousAt ((LatticeDag.Xi.injective_open k).mem_nhds inj)
  rw [Metric.tendsto_nhds]
  intro ε he
  have close : ∀ᶠ y in 𝓝 x, dist (G k y V) (G k x V) < ε / 2 :=
    c.tendsto.eventually (Metric.ball_mem_nhds _ (half_pos he))
  filter_upwards [time h,narrow close] with n on hn
  have i : Integrable (fun y => G k y V * (prod x n y : ℂ)) := by
    simpa only [Function.comp_apply,product] using kernel_integrable p V on
  have peak : ∫ y, G k x V * (prod x n y : ℂ) = G k x V := by
    rw [integral_const_mul, integral_complex_ofReal, unit, Complex.ofReal_one, mul_one]
  have form : S k V (test n ∘ x) - G k x V =
      ∫ y, G k y V * (prod x n y : ℂ) - G k x V * (prod x n y : ℂ) := by
    rw [integral_sub i ((integrable x n).ofReal.const_mul _), peak, p.kernel k V _ on]
    simp only [comp_apply,product]
  rw [dist_eq_norm,form]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le ((integrable x n).const_mul (ε / 2)) ?_) ?_
  · refine Eventually.of_forall fun y => ?_
    simp only [← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonneg x n y)]
    by_cases z : prod x n y = 0
    · simp [z]
    have b : ∀ i, dist (y i) (x i) ≤ width n := by
      intro i
      have a : y i ∈ support ((bump n (x i)).normed volume) :=
        (Finset.prod_ne_zero_iff.mp z) i (Finset.mem_univ _)
      rw [ContDiffBump.support_normed_eq] at a
      exact (Metric.mem_ball.mp a).le
    exact mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (hn y b).le) (nonneg x n y)
  · rw [integral_const_mul,unit,mul_one]
    exact half_lt_self he

theorem fromBoxes_eq (p : PointClauses S G o) (h : ∀ i j, i < j → x i 0 < x j 0) (V : Fin k → Label) :
    fromBoxes S k x V = G k x V :=
  (value p h V).limUnder_eq

end SectorGap.Profiles

#print axioms SectorGap.Profiles.unit
#print axioms SectorGap.Profiles.time
#print axioms SectorGap.Profiles.value
#print axioms SectorGap.Profiles.fromBoxes_eq
