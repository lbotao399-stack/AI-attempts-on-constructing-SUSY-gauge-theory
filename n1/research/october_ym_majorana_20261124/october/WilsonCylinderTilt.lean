-- SPDX-License-Identifier: Apache-2.0
import YM.Extraction.Limits
import YM.Wilson.Symmetry

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Lattice Wilson Extraction Extraction.Order Filter MeasureTheory
open scoped BigOperators Topology

variable {G : Gauge}

/-- On the original finite Wilson torus a positive continuous gauge-invariant
    weight produces a probability, preserves every gauge change, and gives the
    normalized quotient for bounded measurable complex probes. -/
theorem tilted_wilson_law {n : Side} (β : ℝ) (w : Config G n → ℝ)
    (hw : Continuous w) (hp : ∀ U, 0 < w U)
    (hg : ∀ (t : Site n → G.El) U, w (gauge t U) = w U) :
    let μ := law G n β
    let z := ∫ U, w U ∂μ
    let ν := μ.withDensity fun U => ENNReal.ofReal (w U / z)
    0 < z ∧ IsProbabilityMeasure ν ∧
      (∀ t : Site n → G.El, MeasurePreserving (gauge t) ν ν) ∧
      ∀ (F : Config G n → ℂ) (_ : Measurable F) (B : ℝ) (_ : ∀ U, ‖F U‖ ≤ B),
        (∫ U, F U ∂ν) = moment β (fun U => (w U : ℂ) * F U) / (z : ℂ) := by
  intro μ z ν
  have hi : Integrable w μ := continuous_integrable β hw
  have hz : 0 < z := by
    apply (integral_pos_iff_support_of_nonneg (fun U => (hp U).le) hi).mpr
    rw [show Function.support w = Set.univ from Set.eq_univ_of_forall fun U => (hp U).ne']
    simp [μ]
  let weight U := ENNReal.ofReal (w U / z)
  have hme : Measurable weight := (hw.measurable.div_const _).ennreal_ofReal
  have hwt U : 0 ≤ w U / z := (div_pos (hp U) hz).le
  refine ⟨hz, ⟨?_⟩, ?_, ?_⟩
  · change μ.withDensity weight Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    change (∫⁻ U, ENNReal.ofReal (w U / z) ∂μ) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) (Eventually.of_forall hwt),
      integral_div, show (∫ U, w U ∂μ) = z from rfl, div_self hz.ne', ENNReal.ofReal_one]
  · intro t
    have h := law_gauge (G := G) β t
    refine ⟨h.measurable, ?_⟩
    apply Measure.ext
    intro A hA
    change Measure.map (gauge t) (μ.withDensity weight) A = μ.withDensity weight A
    rw [Measure.map_apply h.measurable hA, withDensity_apply _ hA,
      withDensity_apply _ (h.measurable hA), ← lintegral_indicator hA,
      ← lintegral_indicator (h.measurable hA)]
    have he : ((gauge t) ⁻¹' A).indicator weight = (A.indicator weight) ∘ gauge t := by
      classical
      funext U
      by_cases hx : gauge t U ∈ A <;> simp [Set.indicator, hx, weight, hg]
    rw [he]
    have he' := lintegral_map (g := gauge t) (μ := μ) (hme.indicator hA) h.measurable
    rw [show Measure.map (gauge t) μ = μ from h.map_eq] at he'
    exact he'.symm
  · intro F _ _ _
    change (∫ U, F U ∂μ.withDensity weight) = _
    rw [integral_withDensity_eq_integral_toReal_smul hme (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), moment, ← integral_div]
    apply integral_congr_ae
    filter_upwards with U
    simp only [weight, ENNReal.toReal_ofReal (hwt U), Complex.real_smul, Complex.ofReal_div]
    ring

variable (C : Family G)

/-- The actual smeared product of registered insertions before the Wilson integral. -/
def cylinder (N p : ℕ) {n : ℕ} (v : Fin n → C.book.Token) (t : Test n)
    (U : Config G (C.side N p)) : ℂ :=
  (C.S.a N : ℂ) ^ (4*n) * ∑ x : Fin n → Site (C.side N p),
    t (cells C N p x) * ∏ i, C.seen (v i) (x i) U

private theorem cylinder_cont (N p : ℕ) {n : ℕ} (v : Fin n → C.book.Token)
    (t : Test n) : Continuous (cylinder C N p v t) :=
  continuous_const.mul (continuous_finsetSum _ fun x _ =>
    continuous_const.mul (continuous_finsetProd _ fun i _ => C.continuousO N p _ _ (x i)))

theorem cylinder_moment (N p : ℕ) {n : ℕ} (v : Fin n → C.book.Token) (t : Test n) :
    moment (C.beta N p) (cylinder C N p v t) = smears C N p v t := by
  unfold moment cylinder smears
  rw [integral_const_mul, integral_finsetSum _ fun x _ => (C.integrableR v x).const_mul _]
  simp_rw [integral_const_mul, C.num]

/-- The product test has to be a separated test on the concatenated word. -/
theorem cylinder_product {n m : ℕ} (v : Fin n → C.book.Token) (w : Fin m → C.book.Token)
    (t : Test n) (s : Test m) (u : Test (n+m))
    (hu : ∀ (x : Fin n → E4) (y : Fin m → E4),
      u (points (Fin.append x y)) = t (points x) * s (points y))
    (N p : ℕ) (U : Config G (C.side N p)) :
    cylinder C N p (Fin.append v w) u U = cylinder C N p v t U * cylinder C N p w s U := by
  classical
  unfold cylinder
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Site (C.side N p)) n m),
    Fintype.sum_prod_type, Nat.mul_add, pow_add]
  simp only [mul_mul_mul_comm ((C.S.a N : ℂ) ^ (4*n)) _ ((C.S.a N : ℂ) ^ (4*m)) _]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change u (cells C N p (Fin.append x y)) * _ = _
  have hc : cells C N p (Fin.append x y) =
      points (Fin.append (fun i => C.S.place (x i)) (fun j => C.S.place (y j))) := by
    apply congrArg points
    funext k
    refine Fin.addCases ?_ ?_ k <;> intro j <;> simp
  rw [hc, hu, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.appendEquiv_apply, cells]
  ring

/-- A common extraction for the normalized Wilson expectation of a separated probe.
    A single uniform bound on the inserted density perturbation controls every
    finite denominator, each UV row, and the thermodynamic denominator. -/
theorem local_tilt_limit (f : Extraction.Order) (S : Table C.book) (H : f.Ordered C S)
    {n m : ℕ} (v : Fin n → C.book.Token) (w : Fin m → C.book.Token)
    (t : Test n) (s : Test m) (u : Test (n+m))
    (hu : ∀ (x : Fin n → E4) (y : Fin m → E4),
      u (points (Fin.append x y)) = t (points x) * s (points y))
    (q : ℝ) (hq : q < 1) (hb : ∀ N p U, ‖cylinder C N p w s U‖ ≤ q) :
    (∀ N p, 1 + moment (C.beta N p) (cylinder C N p w s) ≠ 0) ∧
    1 + s.applyTo (fun x => S.read x w) ≠ 0 ∧
    f.limits (fun p => suitable C.S p t ∧ suitable C.S p s ∧ suitable C.S p u)
      (fun N p =>
        moment (C.beta N p) (fun U => cylinder C N p v t U * (1 + cylinder C N p w s U)) /
          (1 + moment (C.beta N p) (cylinder C N p w s)))
      ((t.applyTo (fun x => S.read x v) + u.applyTo (fun x => S.read x (Fin.append v w))) /
        (1 + s.applyTo (fun x => S.read x w))) := by
  have bd N p : ‖smears C N p w s‖ ≤ q := by
    rw [← cylinder_moment]
    simpa [moment] using (norm_integral_le_of_norm_le_const (μ := law G (C.side N p) (C.beta N p)) (Eventually.of_forall (hb N p)))
  have nz {z : ℂ} (hz : ‖z‖ ≤ q) : 1 + z ≠ 0 := by
    intro he
    have he' : z = -1 := by linear_combination he
    simp [he'] at hz
    linarith
  obtain ⟨fit, a, ha, hA⟩ := H.reads n v t
  obtain ⟨fis, b, hbb, hB⟩ := H.reads m w s
  obtain ⟨fiu, c, hc, hC⟩ := H.reads (n+m) (Fin.append v w) u
  have br p (hp : suitable C.S p s) : ‖b p‖ ≤ q :=
    le_of_tendsto (hbb p hp).norm (Eventually.of_forall fun j => bd (f.mesh j) p)
  have bS : ‖s.applyTo (fun x => S.read x w)‖ ≤ q :=
    le_of_tendsto hB.norm (fis.mono fun k hk => br (f.per k) hk)
  refine ⟨fun N p => by rw [cylinder_moment]; exact nz (bd N p),
    nz bS, fit.and (fis.and fiu), fun p => (a p + c p) / (1 + b p), ?_, ?_⟩
  · intro p hp
    have den := (tendsto_const_nhds (x := (1:ℂ))).add (hbb p hp.2.1)
    have lim := ((ha p hp.1).add (hc p hp.2.2)).div den (nz (br p hp.2.1))
    refine lim.congr' (Eventually.of_forall fun j => ?_)
    let N := f.mesh j
    have hg := cylinder_product C v w t s u hu N p
    have add : moment (C.beta N p)
        (fun U => cylinder C N p v t U * (1 + cylinder C N p w s U)) =
        smears C N p v t + smears C N p (Fin.append v w) u := by
      have e : (fun U => cylinder C N p v t U * (1 + cylinder C N p w s U)) =
          fun U => cylinder C N p v t U + cylinder C N p (Fin.append v w) u U := by
        funext U; rw [hg U]; ring
      rw [e, ← cylinder_moment, ← cylinder_moment]
      exact integral_add (continuous_integrable _ (cylinder_cont C N p v t))
        (continuous_integrable _ (cylinder_cont C N p _ u))
    change _ = moment (C.beta N p) _ / (1 + moment (C.beta N p) _)
    rw [add, cylinder_moment]
    rfl
  · exact (hA.add hC).div ((tendsto_const_nhds (x := (1:ℂ))).add hB) (nz bS)

end YM.OctoberReview
#print axioms YM.OctoberReview.tilted_wilson_law
#print axioms YM.OctoberReview.cylinder_moment
#print axioms YM.OctoberReview.cylinder_product
#print axioms YM.OctoberReview.local_tilt_limit
