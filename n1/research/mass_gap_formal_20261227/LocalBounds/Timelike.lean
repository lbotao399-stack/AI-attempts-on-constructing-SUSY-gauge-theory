import XuGap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Xu, Appendix C.2. Strict bounds for timelike vacuum vectors

We average squared norms over rotations. A small spatial ball is handled
separately by the vacuum anticommutator estimate. This avoids integrating
a singular function at the vertex, even for a singular joint spectrum.
-/
open Filter Topology MeasureTheory Set Asymptotics
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace XuGap.Timelike

abbrev Four := ℝ × Spatial

def north : Spatial := EuclideanSpace.single 2 1

/-- The timelike part only. The boost contracts the minus component. -/
def window (C e : ℝ) : Set Four :=
  {p | p.1 ≤ C ∧ ‖p.2‖ < p.1 ∧ p.1 - p.2 2 ≤ C * e^2}

def strip (C e : ℝ) : Set Four :=
  {p | p.1 ≤ C ∧ ‖p.2‖ < p.1 ∧ p.1 - ‖p.2‖ ≤ C * e^2}

private theorem window_meas (C e : ℝ) : MeasurableSet (window C e) := by
  have m : Measurable (fun x : Spatial => x 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.measurable
  exact (measurableSet_le measurable_fst measurable_const).inter
    ((measurableSet_lt measurable_snd.norm measurable_fst).inter
      (measurableSet_le (measurable_fst.sub (m.comp measurable_snd)) measurable_const))

private theorem strip_meas (C e : ℝ) : MeasurableSet (strip C e) :=
  (measurableSet_le measurable_fst measurable_const).inter
    ((measurableSet_lt measurable_snd.norm measurable_fst).inter
      (measurableSet_le (measurable_fst.sub measurable_snd.norm) measurable_const))

private theorem coord (x : Spatial) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private theorem in_strip {p : Four} {C e : ℝ} (h : p ∈ window C e) : p ∈ strip C e :=
  ⟨h.1, h.2.1, (sub_le_sub_left ((le_abs_self _).trans (coord p.2 2)) _).trans h.2.2⟩

end XuGap.Timelike

namespace XuGap
open Timelike

-- The upstream declaration audit expects the full suffix after XuGap.
-- Explicit prefixes below keep every public declaration in XuGap.Timelike.

/-- A single spherical cap suffices, with no sign choice at the equator. -/
theorem Timelike.aperture {p : Four} {C e : ℝ} (hc : 0 < C) (he : 0 < e)
    (h : p ∈ window C e) : ‖p.2 - ‖p.2‖ • north‖ ≤ 2*C*e := by
  have hr := h.2.1.le.trans h.1
  have hd : ‖p.2‖ - p.2 2 ≤ C * e^2 := (sub_le_sub_right h.2.1.le _).trans h.2.2
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_norm, north,
    EuclideanSpace.norm_single, EuclideanSpace.inner_single_right]
  simp only [norm_one, one_mul, mul_one, starRingEnd_apply, star_trivial]
  nlinarith [mul_le_mul_of_nonneg_left hd (norm_nonneg p.2),
    mul_le_mul_of_nonneg_right hr (show 0 ≤ C * e^2 by positivity),
    sq_nonneg (C * e)]

/-- The longitudinal light-front formulas for a boost of rapidity log(1/e).
An incoming timelike band up to L e lands in our window at C = 2 L.
Mass preservation is used in quadratic form. -/
theorem Timelike.boost_window {p q : Four} {e L : ℝ} (he : e ∈ Ioc (0:ℝ) 1)
    (ht : ‖p.2‖ < p.1) (hb : p.1 ≤ L * e)
    (plus : q.1 + q.2 2 = (p.1 + p.2 2) / e)
    (minus : q.1 - q.2 2 = e * (p.1 - p.2 2))
    (mass : q.1^2 - ‖q.2‖^2 = p.1^2 - ‖p.2‖^2) :
    q ∈ window (2*L) e := by
  have he0 := he.1
  have hp := (abs_le.mp (coord p.2 2))
  have hl : 0 < L := pos_of_mul_pos_left (((norm_nonneg _).trans_lt ht).trans_le hb) he0.le
  have hm : q.1 - q.2 2 ≤ 2*L*e^2 := by
    rw [minus]
    exact (mul_le_mul_of_nonneg_left (show p.1 - p.2 2 ≤ 2*(L*e) by linarith)
      he0.le).trans_eq (by ring)
  refine ⟨?_,?_,hm⟩
  · have hu : q.1 + q.2 2 ≤ 2*L := by rw [plus]; apply (div_le_iff₀ he0).mpr; linarith
    have hs := mul_le_of_le_one_right (show 0 ≤ 2*L by positivity)
      (pow_le_one₀ he0.le he.2 (n := 2))
    linarith
  · have hq : 0 < q.1 := by
      have ha := div_pos (show 0 < p.1 + p.2 2 by linarith) he0
      have h := mul_pos he0 (show 0 < p.1 - p.2 2 by linarith)
      linarith
    nlinarith [norm_nonneg q.2, mul_pos (sub_pos.mpr ht)
      (show 0 < p.1 + ‖p.2‖ by linarith [norm_nonneg p.2])]

/-- No condition on the mass on the null cone, including its vertex. -/
theorem Timelike.cone_limit (μ : Measure Four) [IsFiniteMeasure μ] (C : ℝ) :
    Tendsto (fun e => μ.real (strip C e)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun e => ∫ p, (strip C e).indicator (fun _ => (1:ℝ)) p ∂μ)
      (𝓝[>] 0) (𝓝 (∫ _p, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    · exact Eventually.of_forall fun e =>
        ((integrable_const _).indicator (strip_meas C e)).aestronglyMeasurable
    · exact Eventually.of_forall fun e => Eventually.of_forall fun p => by
        by_cases hp : p ∈ strip C e <;> simp [hp]
    · exact integrable_const _
    · filter_upwards with p
      refine tendsto_const_nhds.congr' ?_
      by_cases ht : ‖p.2‖ < p.1
      · have hz : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        have hl := (hz.pow 2).const_mul C
        simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at hl
        filter_upwards [hl.eventually_lt_const (sub_pos.mpr ht)] with e he
        exact (indicator_of_not_mem (show p ∉ strip C e from fun hp => (not_le.mpr he) hp.2.2) _).symm
      · exact Eventually.of_forall fun e =>
          (indicator_of_not_mem (show p ∉ strip C e from fun hp => ht hp.2.1) _).symm
  simpa only [integral_indicator_const _ (strip_meas _ _), smul_eq_mul, mul_one,
    integral_zero] using h

#print axioms XuGap.Timelike.aperture
#print axioms XuGap.Timelike.boost_window
#print axioms XuGap.Timelike.cone_limit

/-! ## Angular measure by packing

Only transitivity on the unit sphere and left invariance are needed.
In particular no formula for a pushforward of Haar measure is assumed.
-/

private def Timelike.pole (x y : ℝ) : Spatial :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, √(1-x^2-y^2)]

private theorem Timelike.pole_norm {x y : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2))
    (hy : y ∈ Icc (0:ℝ) (1/2)) : ‖pole x y‖ = 1 := by
  have hs : 0 ≤ 1-x^2-y^2 := by
    nlinarith [pow_le_pow_left₀ hx.1 hx.2 2, pow_le_pow_left₀ hy.1 hy.2 2]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  change √(‖x‖^2 + ‖y‖^2 + ‖√(1-x^2-y^2)‖^2) = 1
  simp only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs]
  rw [show x^2+y^2+(1-x^2-y^2) = 1 by ring, Real.sqrt_one]

private theorem Timelike.grid_eq {n : ℕ} {i j : Fin n} {d : ℝ} (hd : 0 < d)
    (h : |(i.val : ℝ) * (3*d) - (j.val : ℝ) * (3*d)| ≤ 2*d) : i = j := by
  have hb := abs_le.mp h
  rcases lt_trichotomy i.val j.val with hlt | he | hgt
  · have hm : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
    nlinarith
  · exact Fin.ext he
  · have hm : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast hgt
    nlinarith

private theorem Timelike.packing {d : ℝ} (hd : 0 < d) :
    ∃ (n : ℕ) (z : Fin n × Fin n → Spatial), 1 ≤ (n:ℝ)*(6*d) ∧
      (∀ i, ‖z i‖ = 1) ∧ ∀ i j, ‖z i - z j‖ ≤ 2*d → i = j := by
  let n := ⌊1 / (6*d)⌋₊ + 1
  let x : Fin n → ℝ := fun i => i.val * (3*d)
  have hx (i : Fin n) : x i ∈ Icc (0:ℝ) (1/2) := by
    have hi : (i.val:ℝ) ≤ ↑⌊1/(6*d)⌋₊ := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hb := (le_div_iff₀ (by positivity : 0 < 6*d)).mp (hi.trans (Nat.floor_le (by positivity)))
    unfold x
    exact ⟨by positivity, by linarith⟩
  refine ⟨n, fun i => pole (x i.1) (x i.2), ?_, fun i => pole_norm (hx _) (hx _), ?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < 6*d)).mp
    simpa only [n, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (1/(6*d))).le
  · intro i j h
    exact Prod.ext (grid_eq hd ((coord _ 0).trans h)) (grid_eq hd ((coord _ 1).trans h))

/-- Spatial action of the rotations used in the vacuum covariance law. -/
structure Timelike.Axes (G : Type*) [Group G] [MeasurableSpace G] where
  R : G → Spatial ≃ₗᵢ[ℝ] Spatial
  mul : ∀ k g p, R (k*g) p = R k (R g p)
  transitive : ∀ z : Spatial, ‖z‖ = 1 → ∃ k, R k north = z
  measurable : Measurable (fun z : G × Spatial => R z.1 z.2)

variable {G : Type*} [Group G] [MeasurableSpace G]

def Timelike.Axes.turn (A : Axes G) (g : G) (p : Four) : Four := (p.1, A.R g p.2)

private theorem Timelike.Axes.joint (A : Axes G) :
    Measurable (fun z : G × Four => A.turn z.1 z.2) :=
  measurable_snd.fst.prodMk (A.measurable.comp (measurable_fst.prodMk measurable_snd.snd))

variable [MeasurableMul G] (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

/-- Pack disjoint rotated copies of a cap using a square grid lifted
to a hemisphere. Applies also to the double cover of the rotation group. -/
theorem Timelike.Axes.cap (A : Axes G) (p : Spatial) {d : ℝ} (hd : 0 < d) :
    ν.real {g | ‖A.R g p - north‖ ≤ d} ≤ (6*d)^2 := by
  obtain ⟨n,z,hn,hz,hsep⟩ := packing hd
  let F := fun u : Spatial => {g | ‖A.R g p - u‖ ≤ d}
  have hm (u : Spatial) : MeasurableSet (F u) :=
    measurableSet_le ((A.measurable.comp
      (measurable_id.prodMk (measurable_const (a := p)))).sub measurable_const).norm
      measurable_const
  have eq (i) : ν.real (F (z i)) = ν.real (F north) := by
    obtain ⟨k,hk⟩ := A.transitive _ (hz i)
    have pre : (fun g => k * g) ⁻¹' F (z i) = F north := by
      ext g
      change ‖A.R (k*g) p - z i‖ ≤ d ↔ _
      rw [A.mul, ← hk, ← map_sub, LinearIsometryEquiv.norm_map]
      rfl
    rw [measureReal_def, ← measure_preimage_mul ν k (F (z i)), pre]
    rfl
  have disj : (↑(Finset.univ : Finset (Fin n × Fin n)) : Set _).PairwiseDisjoint
      (fun i => F (z i)) := by
    intro i _ j _ hne
    apply Set.disjoint_left.mpr
    intro g hi hj
    apply hne
    apply hsep
    rw [← dist_eq_norm]
    refine (dist_triangle_left _ _ (A.R g p)).trans ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact (add_le_add hi hj).trans_eq (by ring)
  have bound : ν.real (⋃ i ∈ Finset.univ, F (z i)) ≤ 1 := measureReal_le_one
  rw [measureReal_biUnion_finset disj (fun i _ => hm _)] at bound
  simp only [eq, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul] at bound
  calc
    ν.real (F north) ≤ ((n:ℝ)*(6*d))^2 * ν.real (F north) :=
      le_mul_of_one_le_left measureReal_nonneg (one_le_pow₀ hn)
    _ = (6*d)^2 * ((n:ℝ)*n*ν.real (F north)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) bound

#print axioms XuGap.Timelike.Axes.cap

def Timelike.near (a C e : ℝ) : Set Four := window C e ∩ {p | ‖p.2‖ ≤ a}
def Timelike.far (a C e : ℝ) : Set Four := window C e ∩ {p | a < ‖p.2‖}

private theorem Timelike.near_meas (a C e : ℝ) : MeasurableSet (near a C e) :=
  (window_meas C e).inter (measurableSet_le measurable_snd.norm measurable_const)

private theorem Timelike.far_meas (a C e : ℝ) : MeasurableSet (far a C e) :=
  (window_meas C e).inter (measurableSet_lt measurable_const measurable_snd.norm)

variable (μ : Measure Four) [IsFiniteMeasure μ]

omit [MeasurableMul G] [ν.IsMulLeftInvariant] in
private theorem Timelike.Axes.fubini (A : Axes G) {s : Set Four} (hs : MeasurableSet s) :
    Integrable (fun g => μ.real (A.turn g ⁻¹' s)) ν ∧
    Integrable (fun p => ν.real {g | A.turn g p ∈ s}) μ ∧
    (∫ g, μ.real (A.turn g ⁻¹' s) ∂ν) = ∫ p, ν.real {g | A.turn g p ∈ s} ∂μ := by
  let f : G → Four → ℝ := fun g p => s.indicator (fun _ => (1:ℝ)) (A.turn g p)
  have hi : Integrable (Function.uncurry f) (ν.prod μ) := by
    simpa only [f, Function.uncurry, Function.comp_def] using
      (integrable_const (μ := ν.prod μ) (1:ℝ)).indicator (hs.preimage A.joint)
  have h₁ (g) : (∫ p, f g p ∂μ) = μ.real (A.turn g ⁻¹' s) := by
    have hm : Measurable (A.turn g) := A.joint.comp (measurable_const.prodMk measurable_id)
    simpa only [f, Function.comp_def, smul_eq_mul, mul_one] using
      (integral_indicator_const (μ := μ) (1:ℝ) (hs.preimage hm))
  have h₂ (p) : (∫ g, f g p ∂ν) = ν.real {g | A.turn g p ∈ s} := by
    have hm : Measurable (fun g => A.turn g p) := A.joint.comp (measurable_id.prodMk measurable_const)
    simpa only [f, Function.comp_def, smul_eq_mul, mul_one] using
      (integral_indicator_const (μ := ν) (1:ℝ) (hs.preimage hm))
  simp_rw [← h₁, ← h₂]
  exact ⟨hi.integral_prod_left, hi.integral_prod_right, integral_integral_swap hi⟩

/-- Fixed positive lower radius. The pointwise cap bound uses the open
timelike condition before any integration in momentum. -/
theorem Timelike.Axes.fraction (A : Axes G) {a C e : ℝ} (ha : 0 < a) (hc : 0 < C)
    (he : 0 < e) (p : Four) :
    ν.real {g | A.turn g p ∈ far a C e} ≤
      (strip C e).indicator (fun _ => (12*C/a)^2 * e^2) p := by
  by_cases h : ∃ g, A.turn g p ∈ far a C e
  · obtain ⟨g,hg⟩ := h
    have hs : p ∈ strip C e := by
      simpa only [strip, mem_setOf_eq, Axes.turn, LinearIsometryEquiv.norm_map] using in_strip hg.1
    rw [indicator_of_mem hs]
    have hr : a < ‖p.2‖ := by
      simpa only [mem_setOf_eq, Axes.turn, LinearIsometryEquiv.norm_map] using hg.2
    have hp := ha.trans hr
    refine (measureReal_mono ?_).trans ((A.cap ν (‖p.2‖⁻¹ • p.2)
      (d := 2*C*e/a) (by positivity)).trans_eq (by ring))
    intro k hk
    have hq := aperture hc he hk.1
    simp only [Axes.turn, LinearIsometryEquiv.norm_map] at hq
    change ‖A.R k (‖p.2‖⁻¹ • p.2) - north‖ ≤ _
    rw [map_smul, ← inv_smul_smul₀ hp.ne' north, ← smul_sub, norm_smul,
      norm_inv, norm_norm, inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right hq hp.le).trans
      (div_le_div_of_nonneg_left (by positivity) ha hr.le)
  · have hem : {g | A.turn g p ∈ far a C e} = ∅ := by
      ext g
      exact iff_of_false (fun hg => h ⟨g,hg⟩) (by simp)
    rw [hem, measureReal_empty]
    exact indicator_nonneg (fun _ _ => by positivity) _

theorem Timelike.Axes.angular_bound (A : Axes G) {a C e : ℝ} (ha : 0 < a)
    (hc : 0 < C) (he : 0 < e) :
    (∫ g, μ.real (A.turn g ⁻¹' far a C e) ∂ν) ≤ (12*C/a)^2 * μ.real (strip C e) * e^2 := by
  obtain ⟨_,hi,eq⟩ := A.fubini ν μ (far_meas a C e)
  rw [eq]
  refine (integral_mono hi ((integrable_const _).indicator (strip_meas C e))
    (A.fraction ν ha hc he)).trans_eq ?_
  rw [integral_indicator_const _ (strip_meas C e), smul_eq_mul]
  ring

#print axioms XuGap.Timelike.Axes.fraction
#print axioms XuGap.Timelike.Axes.angular_bound

/-! ## Uniform control near the vertex and of rotation differences

The spectral input is the plateau rule for spatial translation averages,
without any estimate involving the size of the plateau. Spatial locality
is used on the vacuum, including mixed pairs of rotated fields.
-/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Timelike.SpatialSpectrum (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  P : Set Four → H →L[ℂ] H
  T : Spatial → H ≃ₗᵢ[ℂ] H
  strong : ∀ v, Continuous (fun x => T x v)
  contract : ∀ s, MeasurableSet s → ‖P s‖ ≤ 1
  nested : ∀ s t, MeasurableSet s → MeasurableSet t → s ⊆ t → ∀ v, P s (P t v) = P s v
  plateau : ∀ s, MeasurableSet s → ∀ f : Spatial → ℂ, Integrable f →
    (∀ p ∈ s, (∫ x, f x * spatialPhase p.2 x) = 1) →
    ∀ v, P s (∫ x, f x • T x v) = P s v

def Timelike.LocalPair (S : SpatialSpectrum H) (R : ℝ) (u v : H) : Prop :=
  ∀ x y : Spatial, R < ‖y-x‖ →
    ⟪S.T x u, S.T y u⟫_ℂ + ⟪S.T y v, S.T x v⟫_ℂ = 0

def Timelike.cost (R C : ℝ) : ℝ :=
  volume.real (Metric.closedBall (0 : Spatial) R) *
    (∫ x, ‖spatialKernel x‖^2) * (2*C)^2

variable [CompleteSpace H]

/-- A vacuum form of C3. In contrast to a fixed band operator norm,
the coefficient keeps both individual vacuum norms visible. -/
theorem Timelike.LocalPair.box {S : SpatialSpectrum H} {u v : H} {R a C e : ℝ}
    (h : LocalPair S R u v) {s : Set Four} (hs : MeasurableSet s)
    (hw : s ⊆ window C e) (ha : 0 < a) (hc : 0 < C) (he : 0 < e)
    (hr : ∀ p ∈ s, ‖p.2‖ ≤ a) :
    ‖S.P s u‖^2 ≤ (‖u‖^2 + ‖v‖^2) * cost R C * a * e^2 := by
  let b : Fin 3 → ℝ := ![2*C*e, 2*C*e, a]
  have hb : ∀ i, 0 < b i := by
    intro i
    fin_cases i <;> simp [b] <;> positivity
  have hp (p : Four) (hps : p ∈ s) : ∀ i, |p.2 i - (0 : Spatial) i| ≤ b i := by
    have h₀ := (coord _ 0).trans (aperture hc he (hw hps))
    have h₁ := (coord _ 1).trans (aperture hc he (hw hps))
    have h₂ := (coord _ 2).trans (hr p hps)
    intro i
    fin_cases i <;> simp [b, north, EuclideanSpace.single_apply] at h₀ h₁ ⊢ <;> assumption
  have ha' (x y : Spatial) :
      ‖⟪S.T x u, S.T y u⟫_ℂ + ⟪S.T y v, S.T x v⟫_ℂ‖ ≤ ‖u‖^2 + ‖v‖^2 := by
    refine (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
      (norm_inner_le_norm _ _)).trans_eq ?_)
    simp only [LinearIsometryEquiv.norm_map, sq]
  obtain ⟨hi,hi₂⟩ := boxKernel_integrable spatialKernel hb 0
  have ct := boxKernel_cont spatialKernel b 0
  have hu := spatial_smear_integrable hi (S.strong u) (M := ‖u‖)
    (fun x => (S.T x).norm_map u |>.le)
  have hv := spatial_smear_integrable (spatial_smear_conj hi ct) (S.strong v) (M := ‖v‖)
    (fun x => (S.T x).norm_map v |>.le)
  have ht := odd_spatial_sq (A := fun x => S.T x u) (B := fun x => S.T x v)
    (by positivity : 0 ≤ ‖u‖^2 + ‖v‖^2) h ha' ct hi₂ hu (S.strong u) hv (S.strong v)
  rw [boxKernel_square spatialKernel hb] at ht
  rw [← S.plateau s hs _ hi (fun p hps => by
    rw [boxKernel_phase hb, boxFrequency_plateau hb (hp p hps)]) u]
  refine (pow_le_pow_left₀ (norm_nonneg _) (((S.P s).le_of_opNorm_le
    (S.contract s hs) _).trans_eq (one_mul _)) 2).trans (ht.trans_eq ?_)
  rw [show b 0 = 2*C*e from rfl, show b 1 = 2*C*e from rfl, show b 2 = a from rfl, cost]
  ring

#print axioms XuGap.Timelike.LocalPair.box

/-- One time-smeared odd field and its adjoint at fixed scale. Locality
is for the full orbits at a common radius. The spectral equality is
required on all measurable sets, independently of the boost. -/
structure Timelike.Smear (G H : Type*) [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] extends SpatialSpectrum H where
  axes : Axes G
  V : G → H ≃ₗᵢ[ℂ] H
  one : ∀ v, V 1 v = v
  rot : ∀ v, Continuous (fun g => V g v)
  ψ : H
  adj : H
  radius : ℝ
  locality : ∀ g k x y, radius < ‖y-x‖ →
    ⟪T x (V g ψ), T y (V k ψ)⟫_ℂ + ⟪T y (V k adj), T x (V g adj)⟫_ℂ = 0
  spectral : Measure Four
  finite : IsFiniteMeasure spectral
  covariance : ∀ s, MeasurableSet s → ∀ g, ‖P s (V g ψ)‖^2 = spectral.real (axes.turn g ⁻¹' s)

variable [TopologicalSpace G]

section Smear

variable (D : Smear G H)

omit [CompleteSpace H] [MeasurableMul G] in
private theorem Timelike.Smear.residual (g : G) :
    LocalPair D.toSpatialSpectrum D.radius (D.ψ - D.V g D.ψ) (D.adj - D.V g D.adj) := by
  intro x y h
  have hh := D.locality 1 1 x y h
  have hg := D.locality g 1 x y h
  have hk := D.locality 1 g x y h
  have gg := D.locality g g x y h
  simp only [D.one] at hh hg hk
  simp only [map_sub, inner_sub_left, inner_sub_right]
  linear_combination hh - hg - hk + gg

omit [MeasurableMul G] in
theorem Timelike.Smear.residual_bound {C e : ℝ} (hc : 0 < C) (he : 0 < e) (g : G) :
    ‖D.P (window C e) (D.ψ - D.V g D.ψ)‖^2 ≤
      (‖D.ψ - D.V g D.ψ‖^2 + ‖D.adj - D.V g D.adj‖^2) * cost D.radius C * C * e^2 :=
  (D.residual g).box (window_meas C e) (Subset.refl _) hc hc he
    (fun _ h => h.2.1.le.trans h.1)

omit [MeasurableMul G] in
theorem Timelike.Smear.vertex_bound {a C e : ℝ} (ha : 0 < a) (hc : 0 < C) (he : 0 < e) (g : G) :
    ‖D.P (near a C e) (D.V g D.ψ)‖^2 ≤
      (‖D.ψ‖^2 + ‖D.adj‖^2) * cost D.radius C * a * e^2 := by
  have h : LocalPair D.toSpatialSpectrum D.radius (D.V g D.ψ) (D.V g D.adj) :=
    D.locality g g
  simpa only [LinearIsometryEquiv.norm_map] using
    h.box (near_meas a C e) inter_subset_left ha hc he (fun _ hp => hp.2)

#print axioms XuGap.Timelike.Smear.residual_bound
#print axioms XuGap.Timelike.Smear.vertex_bound

def Timelike.Smear.intensity (C e : ℝ) (g : G) : ℝ := ‖D.P (window C e) (D.V g D.ψ)‖^2

omit [CompleteSpace H] [MeasurableMul G] [ν.IsMulLeftInvariant] in
private theorem Timelike.Smear.intensity_integrable (C e : ℝ) : Integrable (D.intensity C e) ν := by
  letI := D.finite
  unfold Smear.intensity
  simp_rw [D.covariance _ (window_meas C e)]
  exact (D.axes.fubini ν D.spectral (window_meas C e)).1

/-- The low-radius part costs O(a) after dividing by e². Only the
high-radius part needs the cap estimate. -/
theorem Timelike.Smear.average_bound {a C e : ℝ} (ha : 0 < a) (hc : 0 < C) (he : 0 < e) :
    (∫ g, D.intensity C e g ∂ν) ≤
      ((‖D.ψ‖^2 + ‖D.adj‖^2) * cost D.radius C * a +
        (12*C/a)^2 * D.spectral.real (strip C e)) * e^2 := by
  letI := D.finite
  have hfar := (D.axes.fubini ν D.spectral (far_meas a C e)).1
  let B := (‖D.ψ‖^2 + ‖D.adj‖^2) * cost D.radius C * a * e^2
  have h (g : G) : D.intensity C e g ≤ B + D.spectral.real (D.axes.turn g ⁻¹' far a C e) := by
    have low := D.vertex_bound ha hc he g
    rw [D.covariance _ (near_meas a C e)] at low
    unfold Smear.intensity
    rw [D.covariance _ (window_meas C e)]
    have sub : D.axes.turn g ⁻¹' window C e ⊆
        D.axes.turn g ⁻¹' near a C e ∪ D.axes.turn g ⁻¹' far a C e := by
      intro p hp
      rcases le_or_gt ‖(D.axes.turn g p).2‖ a with h | h
      · exact Or.inl ⟨hp,h⟩
      · exact Or.inr ⟨hp,h⟩
    exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
      (add_le_add low le_rfl))
  refine (integral_mono (D.intensity_integrable ν C e) ((integrable_const B).add hfar) h).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const B) hfar, integral_const, measureReal_univ_eq_one,
    one_smul, add_mul]
  exact add_le_add le_rfl (D.axes.angular_bound ν D.spectral ha hc he)

/-- Full mean square, not a pointwise-in-angle limit. First fix the
vertex cutoff, then shrink the open strip. -/
theorem Timelike.Smear.angular_average {C : ℝ} (hc : 0 < C) :
    (fun e => ∫ g, D.intensity C e g ∂ν) =o[𝓝[>] 0] (fun e => e^2) := by
  letI := D.finite
  refine isLittleO_iff.mpr ?_
  intro c h
  have ht : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hz := ht.const_mul ((‖D.ψ‖^2 + ‖D.adj‖^2) * cost D.radius C)
  rw [mul_zero] at hz
  obtain ⟨a,ha,hl⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from
    self_mem_nhdsWithin).and (hz.eventually_lt_const (half_pos h))).exists
  have hs := (cone_limit D.spectral C).const_mul ((12*C/a)^2)
  rw [mul_zero] at hs
  filter_upwards [self_mem_nhdsWithin, hs.eventually_lt_const (half_pos h)] with e he hu
  have hnn : 0 ≤ ∫ g, D.intensity C e g ∂ν := integral_nonneg fun _ => sq_nonneg _
  rw [Real.norm_of_nonneg hnn,
    Real.norm_of_nonneg (sq_nonneg _)]
  refine (D.average_bound ν ha hc he).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact (add_le_add hl.le hu.le).trans_eq (add_halves _)

#print axioms XuGap.Timelike.Smear.average_bound
#print axioms XuGap.Timelike.Smear.angular_average

/-! The vector average with a fixed weight as in Xu. Young's inequality
at every scalar multiple gives exactly the squared L² cost. -/

private theorem Timelike.Smear.quadratic {x b y : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 2*t*x ≤ t^2*b + y) : x^2 ≤ b*y := by
  rcases hb.eq_or_lt with hb | hb
  · subst b
    by_cases hx : x = 0
    · simp [hx]
    have hc := h ((y+1)/(2*x))
    rw [mul_zero, zero_add, show 2*((y+1)/(2*x))*x = y+1 by field_simp; ring] at hc
    linarith
  · have hh := mul_le_mul_of_nonneg_right (h (x/b)) hb.le
    rw [show 2*(x/b)*x*b = 2*x^2 by field_simp; ring,
      show ((x/b)^2*b+y)*b = x^2+b*y by field_simp; ring] at hh
    linarith

def Timelike.Smear.smooth (w : G → ℂ) : H := ∫ g, w g • D.V g D.ψ ∂ν

omit [MeasurableMul G] [ν.IsMulLeftInvariant] in
theorem Timelike.Smear.smooth_bound {w : G → ℂ}
    (hw : Integrable (fun g => ‖w g‖^2) ν)
    (hi : Integrable (fun g => w g • D.V g D.ψ) ν) (C e : ℝ) :
    ‖D.P (window C e) (D.smooth ν w)‖^2 ≤
      (∫ g, ‖w g‖^2 ∂ν) * ∫ g, D.intensity C e g ∂ν := by
  let P := D.P (window C e)
  let f : G → H := fun g => P (w g • D.V g D.ψ)
  have hf : Integrable f ν := P.integrable_comp hi
  have eq : D.P (window C e) (D.smooth ν w) = ∫ g, f g ∂ν :=
    (P.integral_comp_comm hi).symm
  rw [eq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
    (Smear.quadratic (integral_nonneg (fun _ => sq_nonneg _)) ?_)
  intro t
  have h₁ := hw.const_mul (t^2)
  have h₂ := D.intensity_integrable ν C e
  have le : ∀ g, 2*t * ‖f g‖ ≤ t^2 * ‖w g‖^2 + D.intensity C e g := by
    intro g
    rw [show f g = w g • P (D.V g D.ψ) from map_smul P _ _, norm_smul]
    change _ ≤ _ + ‖P (D.V g D.ψ)‖^2
    nlinarith [sq_nonneg (t*‖w g‖ - ‖P (D.V g D.ψ)‖)]
  have hl := integral_mono (hf.norm.const_mul (2*t)) (h₁.add h₂) le
  simp only [Pi.add_apply] at hl
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul] at hl
  exact hl

theorem Timelike.Smear.smooth_strict {w : G → ℂ} (hw : Integrable (fun g => ‖w g‖^2) ν)
    (hi : Integrable (fun g => w g • D.V g D.ψ) ν) {C : ℝ} (hc : 0 < C) :
    (fun e => D.P (window C e) (D.smooth ν w)) =o[𝓝[>] 0] (fun e => e) := by
  refine isLittleO_iff.mpr ?_
  intro c h
  have hh := (D.angular_average ν hc).const_mul_left (∫ g, ‖w g‖^2 ∂ν)
  filter_upwards [hh.bound (sq_pos_of_pos h)] with e he
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← norm_pow]
  exact (D.smooth_bound ν hw hi C e).trans ((le_abs_self _).trans he)

#print axioms XuGap.Timelike.Smear.smooth_bound
#print axioms XuGap.Timelike.Smear.smooth_strict

variable [OpensMeasurableSpace G] [ν.IsOpenPosMeasure]
include ν

/-- Strong continuity at the identity and mixed locality upgrade the
mean-square limit to the original vector. The neighbourhood is fixed
before taking e to zero. No rate of continuity is required. -/
theorem Timelike.Smear.strict {C : ℝ} (hc : 0 < C) :
    (fun e => D.P (window C e) D.ψ) =o[𝓝[>] 0] (fun e => e) := by
  refine isLittleO_iff.mpr ?_
  intro c h
  let f : G → ℝ := fun g =>
    (‖D.ψ - D.V g D.ψ‖^2 + ‖D.adj - D.V g D.adj‖^2) * cost D.radius C * C
  have hf : Continuous f :=
    ((((continuous_const.sub (D.rot _)).norm.pow 2).add
      ((continuous_const.sub (D.rot _)).norm.pow 2)).mul continuous_const).mul continuous_const
  let U := {g | f g < (c/2)^2}
  have hopen : IsOpen U := isOpen_lt hf continuous_const
  have hone : (1:G) ∈ U := by
    change f 1 < (c/2)^2
    simpa [f, D.one] using (sq_pos_of_pos (half_pos h))
  have hu : 0 < ν.real U := ENNReal.toReal_pos (hopen.measure_pos ν ⟨1,hone⟩).ne' (measure_ne_top _ _)
  have hl := (D.angular_average ν hc).bound (show 0 < ν.real U * (c/2)^2 / 2 by positivity)
  filter_upwards [self_mem_nhdsWithin, hl] with e he ha
  change 0 < e at he
  rw [Real.norm_of_nonneg he.le]
  rw [Real.norm_of_nonneg (sq_nonneg _)] at ha
  by_contra! hn
  have lower : ∀ g ∈ U, (c/2*e)^2 ≤ D.intensity C e g := by
    intro g hg
    have hr : ‖D.P (window C e) (D.ψ - D.V g D.ψ)‖ ≤ c/2 * e := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow]
      exact (D.residual_bound hc he g).trans
        (mul_le_mul_of_nonneg_right (le_of_lt hg) (sq_nonneg _))
    have ht' := norm_add_le (D.P (window C e) (D.ψ - D.V g D.ψ)) (D.P (window C e) (D.V g D.ψ))
    rw [map_sub, sub_add_cancel] at ht'
    rw [map_sub] at hr
    unfold Smear.intensity
    apply pow_le_pow_left₀ (by positivity)
    linarith only [ht', hr, hn]
  have hi := D.intensity_integrable ν C e
  have hb := (integral_mono_ae (integrable_const ((c/2*e)^2)) hi.integrableOn
    ((ae_restrict_mem hopen.measurableSet).mono lower)).trans
    (setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _))
  rw [setIntegral_const, smul_eq_mul] at hb
  have hh := hb.trans ((le_abs_self _).trans ha)
  nlinarith only [hh, show 0 < ν.real U * (c/2)^2 * e^2 by positivity]

#print axioms XuGap.Timelike.Smear.strict

end Smear

/-! ## Returning to the unboosted frame

An odd patch records *equalities* before norm estimation. Its unsmeared
bounded-energy vector and its compact time test are fixed. The shell
kernel may vary with energy, with a common L¹ bound at the fixed relative
shell. Boost coordinates are aligned with the third axis in each patch.
-/

abbrev Timelike.Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

structure Timelike.OddPatch (G H : Type*) [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (j : ℝ) (out : ℝ → H) where
  field : Smear G H
  L : ℝ
  pos : 0 < L
  raw : H
  flow : BandFlow H (2*L)
  bump : ContDiffBump (0 : ℝ)
  short : 4*(2*L)*bump.rOut ≤ 1
  smear : ∀ s : Set Four, MeasurableSet s → (∀ p ∈ s, 0 ≤ p.1 ∧ p.1 ≤ 2*L) →
    timeAverage bump flow.U (field.P s raw) = field.P s field.ψ
  region : ℝ → Set Four
  meas : ∀ e ∈ Ioc (0:ℝ) 1, MeasurableSet (region e)
  origin : ∀ e ∈ Ioc (0:ℝ) 1, ∀ q ∈ region e, ∃ p : Four,
    ‖p.2‖ < p.1 ∧ p.1 ≤ L*e ∧
    q.1 + q.2 2 = (p.1 + p.2 2)/e ∧ q.1 - q.2 2 = e*(p.1 - p.2 2) ∧
    q.1^2 - ‖q.2‖^2 = p.1^2 - ‖p.2‖^2
  K : ℝ
  kernel : ℝ → Momentum → ℂ
  orbit : ℝ → Momentum → H ≃ₗᵢ[ℂ] H
  strong : ∀ e v, Continuous (fun x => orbit e x v)
  test : ∀ᶠ e in 𝓝[>] (0:ℝ), Integrable (kernel e) ∧ (∫ x, ‖kernel e x‖) ≤ K
  boost : ∀ᶠ e in 𝓝[>] (0:ℝ), out e =
    (Real.exp (-(Real.log e⁻¹ * j)) : ℂ) •
      ∫ x, kernel e x • orbit e x (field.P (region e) raw)

variable {j : ℝ} {out : ℝ → H}

omit [MeasurableMul G] in
theorem Timelike.OddPatch.control (D : OddPatch G H j out) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ‖out e‖ ≤
      (2*D.K) * ‖(e^j : ℝ) • D.field.P (window (2*D.L) e) D.field.ψ‖ := by
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1), D.test, D.boost] with e he ht hb
  have he0 := he.1
  let s := window (2*D.L) e
  have hs : MeasurableSet s := window_meas _ _
  have sub : D.region e ⊆ s := by
    intro q hq
    obtain ⟨p,hp,hl,h₁,h₂,hm⟩ := D.origin e he q hq
    exact boost_window he hp hl h₁ h₂ hm
  have hsub : ‖D.field.P (D.region e) D.raw‖ ≤ ‖D.field.P s D.raw‖ := by
    rw [← D.field.nested _ _ (D.meas e he) hs sub D.raw]
    exact ((D.field.P _).le_of_opNorm_le (D.field.contract _ (D.meas e he)) _).trans_eq (one_mul _)
  have hsmeared := timeAverage_removal D.bump D.flow.cont (D.field.P s D.raw) (by
    intro t h
    have hm : 2*D.L*‖t‖ ≤ 1/2 := by
      have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*D.L from mul_nonneg (by norm_num) D.pos.le)
      linarith [D.short]
    rw [norm_sub_rev]
    change ‖(D.flow.U t - 1) (D.field.P s D.raw)‖ ≤ _
    refine (((D.flow.U t - 1).le_of_opNorm_le ((D.flow.distance t).trans hm)) _).trans_eq ?_
    ring)
  rw [D.smear s hs (fun p hp => ⟨(norm_nonneg _).trans hp.2.1.le,hp.1⟩)] at hsmeared
  have hk : 0 ≤ D.K := (integral_nonneg (fun _ => norm_nonneg _)).trans ht.2
  have htest := convolution_L1 volume (D.kernel e) ht.1
    (U := fun x => D.orbit e x (D.field.P (D.region e) D.raw)) (fun x => (D.orbit e x).norm_map _ |>.le)
  have hpow : Real.exp (-(Real.log e⁻¹ * j)) = e^j := by
    rw [Real.log_inv, neg_mul, neg_neg, Real.rpow_def_of_pos he0]
  rw [hb, hpow, norm_smul, Complex.norm_real, norm_smul]
  refine (mul_le_mul_of_nonneg_left (htest.trans (mul_le_mul ht.2
    (hsub.trans hsmeared) (norm_nonneg _) hk)) (norm_nonneg _)).trans_eq ?_
  unfold s
  ring

#print axioms XuGap.Timelike.OddPatch.control

variable [OpensMeasurableSpace G] [ν.IsOpenPosMeasure]
include ν

theorem Timelike.OddPatch.strict (D : OddPatch G H j out) :
    out =o[𝓝[>] 0] (fun e => e^j * e) := by
  have h := D.field.strict ν (show 0 < 2*D.L from mul_pos (by norm_num) D.pos)
  exact (isBigO_iff.mpr ⟨_,D.control⟩).trans_isLittleO
    ((isBigO_refl (fun e : ℝ => e^j) _).smul_isLittleO h)

#print axioms XuGap.Timelike.OddPatch.strict

/-- Finite angular cover and polarization. Fixed coefficients can be
absorbed into each patch kernel. -/
def Timelike.OddRead (G : Type*) [Group G] [MeasurableSpace G] [TopologicalSpace G]
    (j : ℝ) (out : ℝ → H) : Prop :=
  ∃ (n : ℕ) (x : Fin n → ℝ → H), (∀ i, Nonempty (OddPatch G H j (x i))) ∧
    out =ᶠ[𝓝[>] 0] (fun e => ∑ i, x i e)

theorem Timelike.OddRead.strict (h : OddRead G j out) : out =o[𝓝[>] 0] (fun e => e^j * e) := by
  obtain ⟨n,x,hx,eq⟩ := h
  have hs (i) : x i =o[𝓝[>] 0] (fun e => e^j * e) := by
    obtain ⟨d⟩ := hx i
    exact d.strict ν
  exact (IsLittleO.sum (s := Finset.univ) (fun i _ => hs i)).congr' eq.symm .rfl

theorem Timelike.OddRead.spin (k : ℕ) (h : OddRead G ((k:ℝ)+1/2) out) :
    out =o[𝓝[>] 0] (fun e => e^(k+1) * √e) := by
  apply (h.strict ν).congr' .rfl
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0 < e at he
  rw [Real.rpow_add he, Real.rpow_natCast, Real.sqrt_eq_rpow, pow_succ]
  ring

#print axioms XuGap.Timelike.OddRead.strict
#print axioms XuGap.Timelike.OddRead.spin

/-! For even fields the inverse patch is tested in the original frame.
The projected translation law concerns a generator, without a bound.
Both inner odd reads are on that inverse test. -/

structure Timelike.EvenPatch (G H : Type*) [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (j : ℝ) (out : ℝ → H) where
  core : Submodule ℂ H
  S : Superalgebra core
  P : ℝ → Op H
  cut : EnergyCut (S.P 0) P
  Ω : core
  ground : S.P 0 Ω = 0
  fixed : ∀ e, 0 < e → P e Ω = (Ω : H)
  T : Op H
  comm : ∀ e (he : 0 < e), Commute T (S.cutQ cut he.le 0) ∧ Commute T (S.cutBar cut he.le 0)
  s : ℝ
  pos : 0 < s
  d : Momentum →L[ℝ] ℝ
  χ : ℝ → CompactTransfer
  B : ℝ → (Momentum → ℂ) →ₗ[ℂ] Op H
  support : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ k ∈ tsupport (χ e).f, d k ≠ 0
  read : ∀ᶠ e in 𝓝[>] (0:ℝ), out e = T (B e (χ e).f Ω)
  translate : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ (he : 0 < e) (g : CompactTransfer),
    (bispinor S.P 0 0 (cut.core he.le (B e g.f Ω)) : H) =
      B e (fun k => g.f k * (d k : ℂ)) Ω
  A : ℝ → Op H
  inverse : ∀ᶠ e in 𝓝[>] (0:ℝ),
    A e = B e (fun k => ((e*s : ℝ) : ℂ) * ((χ e).f k * (d k : ℂ)⁻¹))
  X : ℝ → H
  Y : ℝ → H
  inner : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ he : 0 < e,
    X e = T (S.cutQ cut he.le 0 (A e Ω) - A e (S.cutQ cut he.le 0 Ω)) ∧
    Y e = T (S.cutBar cut he.le 0 (A e Ω) - A e (S.cutBar cut he.le 0 Ω))
  oddQ : OddRead G (j+1/2) X
  oddBar : OddRead G (j+1/2) Y

omit ν [MeasurableMul G] [OpensMeasurableSpace G] [CompleteSpace H] in
/-- Test the vacuum translation law on the smooth reciprocal patch.
Its normalization is the unboosted transfer radius e s. -/
theorem Timelike.EvenPatch.tested (D : EvenPatch G H j out) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ he : 0 < e,
      D.T (bispinor D.S.P 0 0 (D.cut.core he.le (D.A e D.Ω)) : H) =
        ((e*D.s : ℝ) : ℂ) • out e := by
  filter_upwards [D.support,D.read,D.translate,D.inverse] with e hs hr ht hi
  intro he
  let c : ℂ := (e * D.s : ℝ)
  let g : CompactTransfer :=
    { f := fun k => c * ((D.χ e).f k * (D.d k : ℂ)⁻¹)
      smooth := contDiff_const.mul (patch_reciprocal (D.χ e).smooth D.d hs)
      compact := (D.χ e).compact.mul_right.mul_left }
  have cancel : (fun k => g.f k * (D.d k : ℂ)) = c • (D.χ e).f := by
    funext k
    change c * ((D.χ e).f k * (D.d k : ℂ)⁻¹) * (D.d k : ℂ) = c * (D.χ e).f k
    by_cases h : (D.χ e).f k = 0
    · simp [h]
    have hd := Complex.ofReal_ne_zero.mpr (hs k (subset_closure (s := Function.support (D.χ e).f) h))
    rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hd, mul_one]
  change D.A e = D.B e g.f at hi
  rw [hi, ht he g, cancel, map_smul, ContinuousLinearMap.smul_apply, map_smul, hr]

#print axioms XuGap.Timelike.EvenPatch.tested

omit ν [MeasurableMul G] [OpensMeasurableSpace G] [CompleteSpace H] in
theorem Timelike.EvenPatch.orders (D : EvenPatch G H j out) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ he : 0 < e,
      (2 : ℂ) • (((e*D.s : ℝ) : ℂ) • out e) =
        D.S.cutQ D.cut he.le 0 (D.Y e) + D.S.cutBar D.cut he.le 0 (D.X e) := by
  filter_upwards [D.tested, D.inner] with e h hxy
  intro he
  have hΩ : D.cut.core he.le D.Ω = D.Ω := Subtype.ext (D.fixed e he)
  have hq : D.S.cutQ D.cut he.le 0 D.Ω = 0 := by
    change (D.S.Q 0 (D.cut.core he.le D.Ω) : H) = 0
    rw [hΩ, (D.S.vacuum D.Ω D.ground 0).1, Submodule.coe_zero]
  have hb : D.S.cutBar D.cut he.le 0 D.Ω = 0 := by
    change (D.S.bar 0 (D.cut.core he.le D.Ω) : H) = 0
    rw [hΩ, (D.S.vacuum D.Ω D.ground 0).2, Submodule.coe_zero]
  have ht (v : H) : D.T (D.S.cutQ D.cut he.le 0 v) = D.S.cutQ D.cut he.le 0 (D.T v) :=
    DFunLike.congr_fun (D.comm e he).1.eq v
  have hu (v : H) : D.T (D.S.cutBar D.cut he.le 0 v) = D.S.cutBar D.cut he.le 0 (D.T v) :=
    DFunLike.congr_fun (D.comm e he).2.eq v
  rw [← h he, ← map_smul, ← D.S.cut_mixed D.cut he.le 0 0,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply, map_add, (hxy he).1, (hxy he).2, hb, hq,
    map_zero, sub_zero, sub_zero]
  simp only [ht, hu]

omit ν [MeasurableMul G] [OpensMeasurableSpace G] [CompleteSpace H] in
theorem Timelike.EvenPatch.control (D : EvenPatch G H j out) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), D.s * e * ‖out e‖ ≤ √e * (‖D.X e‖ + ‖D.Y e‖) := by
  filter_upwards [self_mem_nhdsWithin, D.orders] with e he h
  change 0 < e at he
  obtain ⟨hq,hb⟩ := D.S.op_norm D.cut he.le 0
  have ht := (norm_add_le _ _).trans (add_le_add
    ((D.S.cutQ D.cut he.le 0).le_of_opNorm_le hq (D.Y e))
    ((D.S.cutBar D.cut he.le 0).le_of_opNorm_le hb (D.X e)))
  rw [← h he, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg
    (mul_pos he D.pos).le, Complex.norm_ofNat] at ht
  linarith only [ht]

theorem Timelike.EvenPatch.strict (D : EvenPatch G H j out) :
    out =o[𝓝[>] 0] (fun e => e^j * e) := by
  have ho := ((D.oddQ.strict ν).norm_left.add (D.oddBar.strict ν).norm_left)
  refine isLittleO_iff.mpr ?_
  intro c hc
  filter_upwards [self_mem_nhdsWithin, D.control, ho.bound (mul_pos D.pos hc)] with e he hb hh
  change 0 < e at he
  have hp := Real.rpow_pos_of_pos he j
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖D.X e‖ + ‖D.Y e‖),
    Real.norm_of_nonneg (by positivity : 0 ≤ e^(j+1/2)*e), Real.rpow_add he,
    ← Real.sqrt_eq_rpow] at hh
  rw [Real.norm_of_nonneg (mul_pos hp he).le]
  apply le_of_mul_le_mul_left _ (mul_pos D.pos he)
  refine hb.trans ((mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg e)).trans_eq ?_)
  linear_combination D.s * c * e^j * e * Real.sq_sqrt he.le

#print axioms XuGap.Timelike.EvenPatch.orders
#print axioms XuGap.Timelike.EvenPatch.control
#print axioms XuGap.Timelike.EvenPatch.strict

def Timelike.EvenRead (G : Type*) [Group G] [MeasurableSpace G] [TopologicalSpace G]
    (j : ℝ) (out : ℝ → H) : Prop :=
  ∃ (n : ℕ) (x : Fin n → ℝ → H), (∀ i, Nonempty (EvenPatch G H j (x i))) ∧
    out =ᶠ[𝓝[>] 0] (fun e => ∑ i, x i e)

theorem Timelike.EvenRead.strict (h : EvenRead G j out) : out =o[𝓝[>] 0] (fun e => e^j * e) := by
  obtain ⟨n,x,hx,eq⟩ := h
  have hs (i) : x i =o[𝓝[>] 0] (fun e => e^j * e) := by
    obtain ⟨d⟩ := hx i
    exact d.strict ν
  exact (IsLittleO.sum (s := Finset.univ) (fun i _ => hs i)).congr' eq.symm .rfl

theorem Timelike.EvenRead.two (h : EvenRead G 2 out) : out =o[𝓝[>] 0] (fun e => e^3) := by
  apply (h.strict ν).congr_right
  intro e
  rw [show (2:ℝ) = ↑(2:ℕ) by norm_num, Real.rpow_natCast]
  ring

theorem Timelike.OddRead.three_halves (h : OddRead G (3/2) out) :
    out =o[𝓝[>] 0] (fun e => e^2 * √e) := by
  exact OddRead.spin ν 1 (by rw [show ((1:ℕ):ℝ)+1/2 = 3/2 by norm_num]; exact h)

#print axioms XuGap.Timelike.EvenRead.strict
#print axioms XuGap.Timelike.EvenRead.two
#print axioms XuGap.Timelike.OddRead.three_halves

/-- Only the lowest high-spin term needs the vacuum argument.
The other summands can use just the uniform C4 estimate. -/
def Timelike.HighRead (G : Type*) [Group G] [MeasurableSpace G] [TopologicalSpace G] (Y : ℝ → H) : Prop :=
  ∃ (n : ℕ) (x : Fin n → ℝ → H), Y =ᶠ[𝓝[>] 0] (fun e => ∑ i, x i e) ∧
    ∀ i, OddRead G (3/2) (x i) ∨ (x i =O[𝓝[>] 0] (fun e => e^3 * √e))

theorem Timelike.HighRead.strict {Y : ℝ → H} (h : HighRead G Y) :
    Y =o[𝓝[>] 0] (fun e => e^2 * √e) := by
  obtain ⟨n,x,eq,hx⟩ := h
  refine (IsLittleO.sum (s := Finset.univ) (A := x) ?_).congr' eq.symm .rfl
  intro i _
  rcases hx i with ho | hb
  · exact ho.three_halves ν
  refine hb.trans_isLittleO ?_
  refine isLittleO_iff.mpr ?_
  intro c hc
  filter_upwards [Ioc_mem_nhdsGT hc] with e he
  have he0 := he.1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    show e^3 * √e = e * (e^2 * √e) by ring]
  exact mul_le_mul_of_nonneg_right he.2 (by positivity)

#print axioms XuGap.Timelike.HighRead.strict

/-! ## Strict data for the displacement

The following statements use ordinary functions so that they specialize
to the projections of the displacement structures without importing
another candidate file. Each radius, shell and polarization is fixed
before the limit. -/

/-- The four factors in Products.Vacuum and the two single-field inputs
to the displacement. There is no assertion at a moving radius. -/
theorem Timelike.displacement_inputs (bs sb ea ae : ℝ → ℝ → H) (Z Y : ℝ → H)
    (products : ∀ r : ℝ, 1 ≤ r →
      EvenRead G 2 (fun u => (r^3 * r^2) • bs r u) ∧
      EvenRead G 2 (fun u => (r^2 * r^3) • sb r u) ∧
      EvenRead G 2 (fun u => (r^2 * √r * (r^2 * √r)) • ea r u) ∧
      EvenRead G 2 (fun u => (r^2 * √r * (r^2 * √r)) • ae r u))
    (hz : EvenRead G 2 Z) (hy : HighRead G Y) :
    (∀ r : ℝ, 1 ≤ r →
      ((fun u => (r^3 * r^2) • bs r u) =o[𝓝[>] 0] (fun u => u^3)) ∧
      ((fun u => (r^2 * r^3) • sb r u) =o[𝓝[>] 0] (fun u => u^3)) ∧
      ((fun u => (r^2 * √r * (r^2 * √r)) • ea r u) =o[𝓝[>] 0] (fun u => u^3)) ∧
      ((fun u => (r^2 * √r * (r^2 * √r)) • ae r u) =o[𝓝[>] 0] (fun u => u^3))) ∧
    Z =o[𝓝[>] 0] (fun e => e^3) ∧ Y =o[𝓝[>] 0] (fun e => e^2 * √e) := by
  refine ⟨?_,hz.two ν,hy.strict ν⟩
  intro r hr
  obtain ⟨a,b,c,d⟩ := products r hr
  exact ⟨a.two ν,b.two ν,c.two ν,d.two ν⟩

/-- Alternative direct input to StrictM for the whole scaled field,
with M indexed by log radius and the original energy, in that order. -/
theorem Timelike.fixed_radius (M : ℝ → ℝ → H)
    (hm : ∀ t : ℝ, 0 < t → EvenRead G 2
      (fun u => (Real.exp t)^4 • M t (u / Real.exp t))) :
    ∀ t : ℝ, 0 < t → Tendsto
      (fun e => (Real.exp t)^4 * ‖M t e‖ / (Real.exp t * e)^3)
      (𝓝[>] 0) (𝓝 0) := by
  intro t ht
  have hr := Real.exp_pos t
  refine Metric.tendsto_nhds.mpr ?_
  intro c hc
  have h : Tendsto (fun e : ℝ => Real.exp t * e) (𝓝[>] 0) (𝓝[>] 0) := by
    have hi : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.const_mul (Real.exp t),?_⟩
    filter_upwards [self_mem_nhdsWithin] with e he
    exact mul_pos hr he
  filter_upwards [self_mem_nhdsWithin, h.eventually (((hm t ht).two ν).bound (half_pos hc))]
    with e he hb
  change 0 < e at he
  rw [mul_div_cancel_left₀ _ hr.ne', norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at hb
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
  exact lt_of_le_of_lt ((div_le_iff₀ (by positivity)).mpr hb) (half_lt_self hc)

#print axioms XuGap.Timelike.displacement_inputs
#print axioms XuGap.Timelike.fixed_radius

/-! ## Fixed-shell interface before the last charge

For a sample used by the gradient elimination, the radial variable is
log r. Use the uncharged Z and M reads, and the undifferentiated Y.
Extend M by zero outside the integration interval. Only its integrable
majorant, not the limit of its integral, enters the data.
-/

structure Timelike.Sample (G H : Type*) [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  Z : ℝ → H
  M : ℝ → ℝ → H
  Y : ℝ → H
  z : EvenRead G 2 Z
  m : ∀ t : ℝ, 0 < t → EvenRead G 2 (M t)
  y : HighRead G Y
  majorant : ℝ → ℝ
  finite : IntegrableOn majorant (Ioi 0)
  localM : ∀ᶠ e in 𝓝[>] (0:ℝ), IntegrableOn (fun t => ‖M t e‖) (Ioi 0)
  coarse : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t : ℝ, 0 < t → ‖M t e‖ ≤ majorant t * e^3

section Sample

variable (D : Sample G H)

/-- Scalar mass before applying the charge. -/
def Timelike.Sample.radial (e : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), ‖D.M t e‖

theorem Timelike.Sample.radial_strict : D.radial =o[𝓝[>] 0] (fun e => e^3) := by
  have hn : ∀ᶠ e in 𝓝[>] (0:ℝ), e^3 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (pow_pos (show 0 < e from he) 3).ne'
  refine (isLittleO_iff_tendsto' (hn.mono fun _ he h => (he h).elim)).mpr ?_
  have hl : Tendsto (fun e => ∫ t in Ioi (0:ℝ), ‖D.M t e‖ / e^3)
      (𝓝[>] 0) (𝓝 (∫ _t in Ioi (0:ℝ), (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence D.majorant
    · exact D.localM.mono fun _ h => (h.div_const _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, D.coarse] with e he h
      change 0 < e at he
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (by positivity)]
      exact (div_le_iff₀ (pow_pos he 3)).mpr (h t ht)
    · exact D.finite
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (isLittleO_iff_tendsto' (hn.mono fun _ he h => (he h).elim)).mp
        ((D.m t ht).two ν).norm_left
  simpa only [Sample.radial, integral_div, integral_zero] using hl

/-- Before the curl. In order, the square-root charge acts on Z and
the radial integral, the derivative acts on Y, then the far endpoint
is estimated without any vacuum gain. Constants depend on the sample
and fixed relative shell and are absorbed in the comparison below. -/
def Timelike.Sample.budget (e : ℝ) : ℝ :=
  √e * (‖D.Z e‖ + D.radial e) + e * ‖D.Y e‖ + e^4 * √e

theorem Timelike.Sample.budget_strict : D.budget =o[𝓝[>] 0] (fun e => e^3 * √e) := by
  have hz := (isBigO_refl Real.sqrt _).mul_isLittleO
    (((D.z.two ν).norm_left).add (D.radial_strict ν))
  have hy := (isBigO_refl (fun e : ℝ => e) _).mul_isLittleO (D.y.strict ν).norm_left
  have hw : (fun e : ℝ => e^4 * √e) =o[𝓝[>] 0] (fun e => e^3 * √e) := by
    refine isLittleO_iff.mpr ?_
    intro c hc
    filter_upwards [Ioc_mem_nhdsGT hc] with e he
    have he0 := he.1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      show e^4 * √e = e * (e^3 * √e) by ring]
    exact mul_le_mul_of_nonneg_right he.2 (by positivity)
  exact ((hz.congr_right (fun e => mul_comm _ _)).add
    (hy.congr_right (fun e => show e * (e^2 * √e) = e^3 * √e by ring))).add hw

#print axioms XuGap.Timelike.Sample.radial_strict
#print axioms XuGap.Timelike.Sample.budget_strict

end Sample

/-- The finite C7 reconstruction identity after gradient cancellation.
Each tested displacement error uses only a triangle estimate from C6.
The shell ratio and fixed coefficients can be included in the bounded
maps. The number of terms may depend on the shell index. -/
def Timelike.CurlExpansion (G : Type*) [Group G] [MeasurableSpace G] [TopologicalSpace G]
    (out : ℝ → H) : Prop :=
  ∃ (n : ℕ) (a : Fin n → Sample G H) (err : Fin n → ℝ → H)
    (L : Fin n → ℝ → Op H) (K : ℝ), 0 ≤ K ∧
    ∀ᶠ e in 𝓝[>] (0:ℝ),
      (∀ i, ‖err i e‖ ≤ K * (a i).budget e ∧ ‖L i e‖ ≤ K) ∧
      out e = ∑ i, (e:ℂ) • L i e (err i e)

/-- Supply the timelike premise of D2.strict_low or D2.real_tensor by
taking A i m e to be the odd channel, including the reversed channel
when used. The charge of the final variation has not yet acted. -/
theorem Timelike.null_input {ι : Type*} (T : Op H) (Ω : H) (A : ι → ℕ → ℝ → Op H)
    (h : ∀ i m, CurlExpansion G (fun e => T (A i m e Ω))) :
    ∀ i m, (fun e => T (A i m e Ω)) =o[𝓝[>] (0:ℝ)] (fun e => e^4 * √e) := by
  intro i m
  obtain ⟨n,a,err,L,K,hk,hb⟩ := h i m
  have hs (b : Fin n) : (fun e : ℝ => (e:ℂ) • L b e (err b e)) =o[𝓝[>] 0]
      (fun e => e^4 * √e) := by
    have ht := (isBigO_refl (fun e : ℝ => e) _).mul_isLittleO ((a b).budget_strict ν)
    refine IsBigO.trans_isLittleO ?_ (ht.congr_right (fun e => by ring))
    refine isBigO_iff.mpr ⟨K*K, ?_⟩
    filter_upwards [hb] with e he
    obtain ⟨herr,hL⟩ := he.1 b
    rw [norm_smul, Complex.norm_real, norm_mul]
    have hu := ((L b e).le_of_opNorm_le hL (err b e)).trans
      (mul_le_mul_of_nonneg_left (herr.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hk)) hk)
    refine (mul_le_mul_of_nonneg_left hu (norm_nonneg e)).trans_eq ?_
    rw [Real.norm_eq_abs ((a b).budget e)]
    ring
  exact (IsLittleO.sum (s := Finset.univ) (fun b _ => hs b)).congr'
    (hb.mono fun _ he => he.2.symm) .rfl

#print axioms XuGap.Timelike.null_input

end XuGap
