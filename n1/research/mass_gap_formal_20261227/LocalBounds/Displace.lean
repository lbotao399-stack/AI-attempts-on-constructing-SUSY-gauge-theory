import XuGap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Xu §6, displacement before the curl (SU(2))

Against the shell test in B7 take t = log r, 0 ≤ t ≤ log (1/e).
The block map performs the unvaried read. The derivative and charge
are separate outgoing maps. All estimates precede elimination of
the linear gradient. In the strict version use timelike vacuum reads.
-/
open Filter Topology MeasureTheory Set Asymptotics
open scoped InnerProductSpace
noncomputable section
namespace XuGap.Displace


/-- Upper endpoint in the logarithmic coordinate of MotionLimit. -/
def stop (e : ℝ) : ℝ := Real.log e⁻¹

/-- e^(7/2), also defined at zero without division. -/
def scale (e : ℝ) : ℝ := e^3 * √e

private theorem small : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioc (0:ℝ) 1 :=
  Ioc_mem_nhdsGT zero_lt_one

private theorem stop_nn {e : ℝ} (he : e ∈ Ioc (0:ℝ) 1) : 0 ≤ stop e :=
  Real.log_nonneg ((one_le_inv₀ he.1).mpr he.2)

private theorem little_of_ratio {H : Type} [NormedAddCommGroup H] {f : ℝ → H} {d : ℝ → ℝ}
    (hd : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < d e)
    (h : Tendsto (fun e => ‖f e‖ / d e) (𝓝[>] 0) (𝓝 0)) :
    f =o[𝓝[>] 0] d := by
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [hd, h.eventually (gt_mem_nhds hc)] with e he hle
  rw [Real.norm_of_nonneg he.le]
  exact (div_le_iff₀ he).mp (le_of_lt hle)

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- One tested read. The upper endpoint depends on the energy at which
the data are used. B has no charge or derivative attached. -/
structure Terms (E H : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] where
  B : E →L[ℂ] H
  p : E →L[ℂ] H
  q : E →L[ℂ] H
  Z : E
  M : ℝ → E
  Y : E
  W : H

namespace Terms
variable (D : Terms E H)

def radial (e : ℝ) : E := ∫ t in (0:ℝ)..stop e, D.M t

def error (e : ℝ) : H := D.q (D.Z + D.radial e) + D.p D.Y - D.W

/-- Remaining single-field and action ports once the six separated
products have been specified. The p and q costs use the shell reads,
and do not assert smallness of any varied field. -/
structure Costs (e s A : ℝ) : Prop where
  evenZ : ‖D.B D.Z‖ ≤ A * e^3 * √s
  oddY : ‖D.B D.Y‖ ≤ A * (e^2 * √e) * (s * √s)
  chargeZ : ‖D.q D.Z‖ ≤ A * √e * ‖D.B D.Z‖
  chargeM : ∀ t ∈ Ioc 0 (stop e), ‖D.q (D.M t)‖ ≤ A * √e * ‖D.B (D.M t)‖
  diffY : ‖D.p D.Y‖ ≤ A * (e * s) * ‖D.B D.Y‖

/-- The two powers of the scaled units account for r^4 M and r^(9/2) W.
C4 is applied at r e, with the same ratio s. At the far end r e = 1.
Y is the undifferentiated high-spin sum. The action costs are required
only on individual fields, never on a displacement integral. -/
structure Boost (e s A : ℝ) : Prop extends D.Costs e s A where
  evenM : ∀ t ∈ Icc 0 (stop e),
    (Real.exp t)^4 * ‖D.B (D.M t)‖ ≤ A * (Real.exp t * e)^3 * √s
  oddW : (e⁻¹)^4 * √(e⁻¹) * ‖D.W‖ ≤ A * (s * √s)

structure Inputs (e s A : ℝ) : Prop extends D.Boost e s A where
  localM : IntervalIntegrable D.M volume 0 (stop e)

variable {D} {e s A S : ℝ}

/-- Xu (6.4) after returning to the original units. -/
theorem Inputs.point (h : D.Inputs e s A) {t : ℝ} (ht : t ∈ Icc 0 (stop e)) :
    ‖D.B (D.M t)‖ ≤ A * e^3 * √s * Real.exp (-t) := by
  apply le_of_mul_le_mul_left _ (pow_pos (Real.exp_pos t) 4)
  refine (h.evenM t ht).trans_eq ?_
  rw [Real.exp_neg]
  field_simp
  ring

/-- The zero extension normalized by e^3. -/
def density (D : Terms E H) (e : ℝ) : ℝ → ℝ :=
  (Ioc 0 (stop e)).indicator (fun t => ‖D.B (D.M t)‖ / e^3)

def mass (D : Terms E H) (e : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), D.density e t

private theorem Inputs.meas (h : D.Inputs e s A) (he : e ∈ Ioc (0:ℝ) 1) :
    IntegrableOn (D.density e) (Ioi 0) := by
  apply Integrable.integrableOn
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (stop_nn he)).mp h.localM
  exact (D.B.integrable_comp hi).norm.div_const _

private theorem Inputs.majorant (h : D.Inputs e s A) (he : 0 < e)
    (hA : 0 ≤ A) (t : ℝ) : ‖D.density e t‖ ≤ A * √s * Real.exp (-t) := by
  unfold density
  by_cases ht : t ∈ Ioc 0 (stop e)
  · rw [indicator_of_mem ht, Real.norm_of_nonneg (by positivity)]
    apply (div_le_iff₀ (pow_pos he 3)).mpr
    exact (h.point ⟨ht.1.le, ht.2⟩).trans_eq (by ring)
  · rw [indicator_of_not_mem ht, norm_zero]
    positivity

private theorem mass_eq (D : Terms E H) (e : ℝ) :
    D.mass e = (∫ t in Ioc 0 (stop e), ‖D.B (D.M t)‖) / e^3 := by
  unfold mass density
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc 0 (stop e) ⊆ Ioi 0 from fun _ hx => hx.1), integral_div]

theorem Inputs.mass_le (h : D.Inputs e s A) (he : e ∈ Ioc (0:ℝ) 1) (hA : 0 ≤ A) :
    D.mass e ≤ A * √s := by
  have hi := (integrableOn_exp_neg_Ioi 0).const_mul (A * √s)
  have hb : D.mass e ≤ ∫ t in Ioi (0:ℝ), A * √s * Real.exp (-t) :=
    integral_mono (h.meas he) hi fun t => (le_abs_self _).trans (h.majorant he.1 hA t)
  simpa only [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] using hb

/-- C5 is applied to the *scaled* even field at each fixed r only.
No statement about a sequence of increasing radii is needed. -/
def StrictM (F : ℝ → Terms E H) : Prop :=
  ∀ t : ℝ, 0 < t → Tendsto
    (fun e => (Real.exp t)^4 * ‖(F e).B ((F e).M t)‖ / (Real.exp t * e)^3)
    (𝓝[>] 0) (𝓝 0)

variable {F : ℝ → Terms E H}

private theorem StrictM.pointwise (h : StrictM F) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun e => (F e).density e t) (𝓝[>] 0) (𝓝 0) := by
  have hr := Real.exp_pos t
  have hr' : 0 < (Real.exp t)⁻¹ := inv_pos.mpr hr
  have hl := (h t ht).div_const (Real.exp t)
  rw [zero_div] at hl
  apply hl.congr'
  filter_upwards [Ioc_mem_nhdsGT hr'] with e he
  have he0 : 0 < e := he.1
  have ht' : t ≤ stop e := (Real.le_log_iff_exp_le (inv_pos.mpr he0)).mpr
    ((le_inv_comm₀ hr he0).mpr he.2)
  unfold density
  rw [indicator_of_mem (show t ∈ Ioc 0 (stop e) from ⟨ht, ht'⟩)]
  field_simp
  ring

theorem StrictM.mass_zero (h : StrictM F) (hA : 0 ≤ A)
    (hF : ∀ᶠ e in 𝓝[>] (0:ℝ), (F e).Inputs e s A) :
    Tendsto (fun e => (F e).mass e) (𝓝[>] 0) (𝓝 0) := by
  have hl : Tendsto (fun e => (F e).mass e) (𝓝[>] 0)
      (𝓝 (∫ _t in Ioi (0:ℝ), (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun t => A * √s * Real.exp (-t))
    · filter_upwards [small, hF] with e he hi
      exact (hi.meas he).aestronglyMeasurable
    · filter_upwards [small, hF] with e he hi
      exact Eventually.of_forall (hi.majorant he.1 hA)
    · exact (integrableOn_exp_neg_Ioi 0).const_mul _
    · exact (ae_restrict_mem measurableSet_Ioi).mono (fun _ ht => h.pointwise ht)
  simpa only [integral_zero] using hl

variable [CompleteSpace E] [CompleteSpace H]

/-- Push the read under the actual B7 integral, taking the norm only then. -/
private theorem Inputs.read_le (h : D.Inputs e s A) (he : e ∈ Ioc (0:ℝ) 1)
    (L : E →L[ℂ] H) {c : ℝ}
    (hl : ∀ t ∈ Ioc 0 (stop e), ‖L (D.M t)‖ ≤ c * ‖D.B (D.M t)‖) :
    ‖L (D.radial e)‖ ≤ c * (D.mass e * e^3) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (stop_nn he)).mp h.localM
  have he0 := he.1
  unfold radial
  rw [← L.intervalIntegral_comp_comm h.localM, intervalIntegral.integral_of_le (stop_nn he),
    mass_eq, div_mul_cancel₀ _ (pow_ne_zero 3 he0.ne'), ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact integral_mono_ae (L.integrable_comp hi).norm
    ((D.B.integrable_comp hi).norm.const_mul c)
    ((ae_restrict_mem measurableSet_Ioc).mono hl)

private theorem Inputs.radial_ratio (h : D.Inputs e s A) (he : e ∈ Ioc (0:ℝ) 1) :
    ‖D.B (D.radial e)‖ / e^3 ≤ D.mass e := by
  have h' := h.read_le he D.B (c := 1) (fun _ _ => by rw [one_mul])
  rw [one_mul] at h'
  exact (div_le_iff₀ (pow_pos he.1 3)).mpr h'

theorem Inputs.integral (h : D.Inputs e s A) (he : e ∈ Ioc (0:ℝ) 1) (hA : 0 ≤ A) :
    ‖D.B (D.radial e)‖ ≤ A * e^3 * √s := by
  have h' := (div_le_iff₀ (pow_pos he.1 3)).mp
    ((h.radial_ratio he).trans (h.mass_le he hA))
  exact h'.trans_eq (by ring)

theorem StrictM.integral (h : StrictM F) (hA : 0 ≤ A)
    (hF : ∀ᶠ e in 𝓝[>] (0:ℝ), (F e).Inputs e s A) :
    (fun e => (F e).B ((F e).radial e)) =o[𝓝[>] 0] (fun e => e^3) := by
  refine little_of_ratio (small.mono (fun e he => pow_pos he.1 3)) ?_
  refine squeeze_zero' ?_ ?_ (h.mass_zero hA hF)
  · filter_upwards [small] with e he
    exact div_nonneg (norm_nonneg _) (pow_pos he.1 3).le
  · filter_upwards [small, hF] with e he hi
    exact hi.radial_ratio he

omit [CompleteSpace E] [CompleteSpace H] in
theorem Inputs.endpoint (h : D.Inputs e s A) (he : 0 < e) :
    ‖D.W‖ ≤ A * (e^4 * √e) * (s * √s) := by
  have hw := h.oddW
  rw [Real.sqrt_inv, inv_pow, ← mul_inv, inv_mul_le_iff₀ (by positivity)] at hw
  exact hw.trans_eq (by ring)

omit [CompleteSpace E] [CompleteSpace H] in
theorem Inputs.derivative (h : D.Inputs e s A) (he : 0 < e) (hs : 0 < s) (hA : 0 ≤ A) :
    ‖D.p D.Y‖ ≤ A^2 * scale e * (s^2 * √s) := by
  refine h.diffY.trans ((mul_le_mul_of_nonneg_left h.oddY (by positivity)).trans_eq ?_)
  unfold scale
  ring

/-- All four costs before absorbing s or e into a constant. -/
theorem Inputs.powers (h : D.Inputs e s A) (he : e ∈ Ioc (0:ℝ) 1)
    (hs : 0 < s) (hA : 0 ≤ A) :
    ‖D.error e‖ ≤ (2*A^2 + A^2*s^2 + A*e*s) * scale e * √s := by
  have he0 := he.1
  have hz := h.chargeZ.trans (mul_le_mul_of_nonneg_left h.evenZ (by positivity))
  have hm := (h.read_le he D.q h.chargeM).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (h.mass_le he hA) (pow_pos he0 3).le) (by positivity))
  unfold error
  rw [map_add]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hz hm))
      (h.derivative he0 hs hA))) (h.endpoint he0)).trans_eq ?_)
  unfold scale
  ring

/-- One constant works on the full range 0 < s ≤ S, including s → 0. -/
theorem Inputs.uniform (h : D.Inputs e s A) (he : e ∈ Ioc (0:ℝ) 1)
    (hs : s ∈ Ioc (0:ℝ) S) (hA : 0 ≤ A) :
    ‖D.error e‖ ≤ (2*A^2 + A^2*S^2 + A*S) * scale e * √s := by
  have he0 := he.1
  have hs0 := hs.1
  have he1 := he.2
  have hs1 := hs.2
  refine (h.powers he hs0 hA).trans ?_
  unfold scale
  have hes : A * e * s ≤ A * S := by
    calc
      _ ≤ A * 1 * S := by gcongr
      _ = _ := by ring
  gcongr

/-- Unvaried C5 inputs only. In particular, W at 1/e has no strict
hypothesis, and neither the charge variation nor the derivative is an
input to Strict. -/
structure Strict (F : ℝ → Terms E H) : Prop where
  m : StrictM F
  z : (fun e => (F e).B (F e).Z) =o[𝓝[>] 0] (fun e => e^3)
  y : (fun e => (F e).B (F e).Y) =o[𝓝[>] 0] (fun e => e^2 * √e)

private theorem ratio_of_little {X : Type} [NormedAddCommGroup X] {f : ℝ → X} {d : ℝ → ℝ}
    (hd : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < d e) (h : f =o[𝓝[>] 0] d) :
    Tendsto (fun e => ‖f e‖ / d e) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hd, h.bound (half_pos hε)] with e he hle
  rw [dist_zero_right, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) he.le)]
  rw [Real.norm_of_nonneg he.le] at hle
  exact lt_of_le_of_lt ((div_le_iff₀ he).mpr hle) (half_lt_self hε)

private theorem Inputs.ratio (h : D.Inputs e s A) (he : e ∈ Ioc (0:ℝ) 1) :
    ‖D.error e‖ / scale e ≤
      A * (‖D.B D.Z‖ / e^3 + D.mass e) +
        (A*s) * (‖D.B D.Y‖ / (e^2 * √e)) + (A * (s * √s)) * e := by
  have he0 := he.1
  have he' := Real.sqrt_pos.mpr he0
  unfold error scale
  rw [map_add]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h.chargeZ (h.read_le he D.q h.chargeM))) h.diffY))
    (h.endpoint he0)).trans_eq ?_)
  field_simp
  ring

/-- Strict error on timelike vacuum outputs at fixed s. No division
by the shell width or a null transfer component takes place here. -/
theorem Strict.remainder (h : Strict F) (hA : 0 ≤ A)
    (hF : ∀ᶠ e in 𝓝[>] (0:ℝ), (F e).Inputs e s A) :
    (fun e => (F e).error e) =o[𝓝[>] 0] scale := by
  have hz := ratio_of_little (small.mono (fun _ he => pow_pos he.1 3)) h.z
  have hy := ratio_of_little (small.mono (fun _ he =>
    mul_pos (pow_pos he.1 2) (Real.sqrt_pos.mpr he.1))) h.y
  have hw : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := (((hz.add (h.m.mass_zero hA hF)).const_mul A).add
    (hy.const_mul (A*s))).add (hw.const_mul (A * (s * √s)))
  simp only [mul_zero, add_zero] at ht
  have pos : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < scale e := small.mono fun _ he =>
    mul_pos (pow_pos he.1 3) (Real.sqrt_pos.mpr he.1)
  refine little_of_ratio pos (squeeze_zero' ?_ ?_ ht)
  · exact pos.mono fun _ he => div_nonneg (norm_nonneg _) he.le
  · filter_upwards [small, hF] with e he hi
    exact hi.ratio he

/-- Uniform shell quantifiers and the separate fixed-ratio limit.
The same implication applies to another family for the adjoint. -/
theorem shells {ι : Type*} (T : ι → ℝ → ℝ → Terms E H) {e₀ : ℝ}
    (h₀ : 0 < e₀) (hA : 0 ≤ A)
    (hc : ∀ i s e, s ∈ Ioc (0:ℝ) S → e ∈ Ioc (0:ℝ) e₀ → (T i s e).Inputs e s A) :
    (∀ i s e, s ∈ Ioc (0:ℝ) S → e ∈ Ioc (0:ℝ) (min e₀ 1) →
      ‖(T i s e).error e‖ ≤ (2*A^2 + A^2*S^2 + A*S) * scale e * √s) ∧
    ∀ i s, s ∈ Ioc (0:ℝ) S → Strict (T i s) → (fun e => (T i s e).error e) =o[𝓝[>] 0] scale := by
  constructor
  · intro i s e hs he
    obtain ⟨he₀, he₁⟩ := le_min_iff.mp he.2
    exact (hc i s e hs ⟨he.1, he₀⟩).uniform ⟨he.1, he₁⟩ hs hA
  · intro i s hs hv
    apply hv.remainder hA
    filter_upwards [Ioc_mem_nhdsGT h₀] with e he
    exact hc i s e hs he

section Transfer
variable {O V Z : Type} [Ring O] [Algebra ℂ O]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup Z] [Module ℂ Z]

/-- Shared data on a circle, chosen before evaluating at the retained
spinor. Neither e nor the test is varied inside this construction. -/
structure Circle (O E Z : Type) [Ring O] [Algebra ℂ O]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [AddCommGroup Z] [Module ℂ Z]
    (e : ℝ) where
  K : Z →ₗ[ℂ] E
  G : RayGradient O E Z
  N : Z → ℝ → E
  limit : ∀ z, RayLimit (stop e) (fun j t => G.word j t z) (N z)

def Circle.gradient (C : Circle O E Z e) (he : e ∈ Ioc (0:ℝ) 1) : Z →ₗ[ℂ] E :=
  C.K + C.G.integrated C.N (stop_nn he) C.limit

/-- Input to MotionLimit.transfer, with both outgoing actions and the
whole radial family tied to the estimates above. The unit equality
is the B6 port. The spectral test d has already been chosen. -/
structure Match (D : Terms E H) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : Circle O E Z e) (z : Z) (v : ℂ) (w : Momentum)
    (a : Momentum → H) (d : CompactTransfer) where
  outside : MotionLimit O V v D.p D.q (stop e)
  realizes : C.G.Realizes outside z
  initial : outside.U = D.p (C.K z) + D.q D.Z + D.p D.Y
  plus : outside.plus = offsetRead a ((1/2:ℝ) • w) d
  minus : outside.minus = offsetRead a (-((1/2:ℝ) • w)) d
  motion : D.M = outside.M
  far : D.W = outside.W

variable {C : Circle O E Z e} {z : Z} {v : ℂ} {w : Momentum}
  {a : Momentum → H} {d g : CompactTransfer}

omit [CompleteSpace E] [CompleteSpace H] in
theorem Match.inputs (m : D.Match V C z v w a d) (he : e ∈ Ioc (0:ℝ) 1)
    (b : D.Boost e s A) : D.Inputs e s A := by
  refine ⟨b, ?_⟩
  rw [m.motion]
  exact m.outside.exactPart.integrable (stop_nn he)

theorem Match.identity (m : D.Match V C z v w a d) (he : e ∈ Ioc (0:ℝ) 1)
    (ha : Continuous a) {c : ℝ} (hb : ∀ x, ‖a x‖ ≤ c) :
    offsetRead a 0 (d.root v w) - D.p (C.gradient he z) = D.error e := by
  have hh := m.outside.transfer ((one_le_inv₀ he.1).mpr he.2) C.G C.N C.limit
    z m.realizes C.K D.Z D.Y m.initial d w ha hb m.plus m.minus
  unfold error radial Circle.gradient stop
  rw [hh, m.motion, m.far]
  abel

/-- The test chosen by B4 is common to all the retained spinors.
Only the individual reads, not the linear gradient, are indexed by i.
Here i may be any set of samples, finite or infinite. -/
theorem divided {ι : Type*} (he : e ∈ Ioc (0:ℝ) 1) (hs : s ∈ Ioc (0:ℝ) S)
    (hA : 0 ≤ A) (hv : v ≠ 0) (hw : ∀ k ∈ tsupport g.f, |⟪k,w⟫_ℝ| ≤ 1)
    (z : ι → Z) (a : ι → Momentum → H) (ha : ∀ i, Continuous (a i))
    (hb : ∀ i, ∃ c, ∀ x, ‖a i x‖ ≤ c)
    (source : ∀ d : CompactTransfer, tsupport d.f ⊆ tsupport g.f →
      (∀ k, d.f k = g.f k * (rootFactor v ⟪k,w⟫_ℝ)⁻¹) →
      ∃ (C : Circle O E Z e) (T : ι → Terms E H),
        ∀ i, Nonempty ((T i).Match V C (z i) v w (a i) d) ∧ (T i).Boost e s A) :
    ∃ (d : CompactTransfer) (C : Circle O E Z e) (T : ι → Terms E H),
      tsupport d.f ⊆ tsupport g.f ∧ d.root v w = g ∧
      ∀ i, Nonempty ((T i).Match V C (z i) v w (a i) d) ∧ (T i).Inputs e s A ∧
        offsetRead (a i) 0 g - (T i).p (C.gradient he (z i)) = (T i).error e ∧
        ‖offsetRead (a i) 0 g - (T i).p (C.gradient he (z i))‖ ≤
          (2*A^2 + A^2*S^2 + A*S) * scale e * √s := by
  obtain ⟨d, hd, inv, root⟩ := g.divide hv w hw
  obtain ⟨C, T, hT⟩ := source d hd inv
  refine ⟨d, C, T, hd, root, ?_⟩
  intro i
  obtain ⟨⟨m⟩, b⟩ := hT i
  obtain ⟨_, hbi⟩ := hb i
  have h := m.identity he (ha i) hbi
  rw [root] at h
  refine ⟨⟨m⟩, m.inputs he b, h, ?_⟩
  rw [h]
  exact (m.inputs he b).uniform he hs hA

/-- Fixed s, timelike vacuum, on exactly the divided B7 reads.
The linkage to the limiting family only needs to hold eventually. -/
theorem Strict.tested (h : Strict F) (hA : 0 ≤ A) (v : ℂ) (w : Momentum)
    (z : Z) (a : ℝ → Momentum → H) (g : ℝ → CompactTransfer) (L : ℝ → Z →ₗ[ℂ] E)
    (link : ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ (he : e ∈ Ioc (0:ℝ) 1) (d : CompactTransfer)
      (C : Circle O E Z e) (c : ℝ), d.root v w = g e ∧ L e = C.gradient he ∧
      Continuous (a e) ∧ (∀ x, ‖a e x‖ ≤ c) ∧
      Nonempty ((F e).Match V C z v w (a e) d) ∧ (F e).Boost e s A) :
    (fun e => offsetRead (a e) 0 (g e) - (F e).p (L e z)) =o[𝓝[>] 0] scale := by
  have hi : ∀ᶠ e in 𝓝[>] (0:ℝ), (F e).Inputs e s A ∧
      offsetRead (a e) 0 (g e) - (F e).p (L e z) = (F e).error e := by
    filter_upwards [link] with e hl
    obtain ⟨he, d, C, c, hd, hL, ha, hb, ⟨m⟩, b⟩ := hl
    rw [← hd, hL]
    exact ⟨m.inputs he b, m.identity he ha hb⟩
  apply isLittleO_iff.mpr
  intro ε hε
  filter_upwards [hi, (h.remainder hA (hi.mono fun _ h' => h'.1)).bound hε] with e hl hr
  rw [hl.2]
  exact hr

end Transfer

section Products
omit [CompleteSpace E] [CompleteSpace H]

/-- Unscaled separated product reads at physical distance r, cutoff
u in rH units, and one fixed s. The arguments are r and u, in order.
Each read is of the whole product, with no intermediate projection. -/
structure Products (H : Type) where
  bs : ℝ → ℝ → H
  sb : ℝ → ℝ → H
  ea : ℝ → ℝ → H
  ae : ℝ → ℝ → H
  asig : ℝ → ℝ → H
  siga : ℝ → ℝ → H

variable (P : Products H)

def Products.m (r u : ℝ) : H :=
  (r/2) • (P.bs r u - P.sb r u + (P.ea r u + P.ae r u))

def Products.scaled (r u : ℝ) : H :=
  (r^3 * r^2) • P.bs r u - (r^2 * r^3) • P.sb r u +
    ((r^2 * √r * (r^2 * √r)) • P.ea r u + (r^2 * √r * (r^2 * √r)) • P.ae r u)

theorem Products.rescale {r : ℝ} (hr : 0 < r) (u : ℝ) :
    r^4 * ‖P.m r u‖ = (1/2:ℝ) * ‖P.scaled r u‖ := by
  have hr5 : r^2 * √r * (r^2 * √r) = r^5 := by
    calc
      _ = r^4 * (√r)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hr.le]; ring
  unfold Products.m Products.scaled
  rw [hr5, ← pow_add, ← pow_add]
  norm_num only
  rw [← smul_sub, ← smul_add, ← smul_add, norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  ring

/-- C4 on the four even products in scaled units. The common constant
A is chosen twice as large as each individual constant. -/
def Products.Even (s A : ℝ) : Prop :=
  ∀ r u : ℝ, 1 ≤ r → u ∈ Ioc (0:ℝ) 1 →
    ‖(r^3 * r^2) • P.bs r u‖ ≤ A/2 * u^3 * √s ∧
    ‖(r^2 * r^3) • P.sb r u‖ ≤ A/2 * u^3 * √s ∧
    ‖(r^2 * √r * (r^2 * √r)) • P.ea r u‖ ≤ A/2 * u^3 * √s ∧
    ‖(r^2 * √r * (r^2 * √r)) • P.ae r u‖ ≤ A/2 * u^3 * √s

def Products.Odd (s A : ℝ) : Prop :=
  ∀ r u : ℝ, 1 ≤ r → u ∈ Ioc (0:ℝ) 1 →
    ‖(r^2 * √r * r^2) • P.asig r u‖ ≤ A/2 * (u^2 * √u) * (s * √s) ∧
    ‖(r^2 * (r^2 * √r)) • P.siga r u‖ ≤ A/2 * (u^2 * √u) * (s * √s)

/-- Fixed-radius C5, expressed directly as four small-o hypotheses in
the energy variable of the rescaled units. -/
def Products.Vacuum : Prop :=
  ∀ r : ℝ, 1 ≤ r →
    ((fun u => (r^3 * r^2) • P.bs r u) =o[𝓝[>] 0] (fun u => u^3)) ∧
    ((fun u => (r^2 * r^3) • P.sb r u) =o[𝓝[>] 0] (fun u => u^3)) ∧
    ((fun u => (r^2 * √r * (r^2 * √r)) • P.ea r u) =o[𝓝[>] 0] (fun u => u^3)) ∧
    ((fun u => (r^2 * √r * (r^2 * √r)) • P.ae r u) =o[𝓝[>] 0] (fun u => u^3))

def Products.Reads (D : Terms E H) (e : ℝ) : Prop :=
  (∀ t ∈ Icc 0 (stop e), D.B (D.M t) = P.m (Real.exp t) (Real.exp t * e)) ∧
  D.W = P.asig e⁻¹ 1 + P.siga e⁻¹ 1

variable {P}

theorem Products.Even.motion (h : P.Even s A) (he : e ∈ Ioc (0:ℝ) 1)
    (read : P.Reads D e) (t : ℝ) (ht : t ∈ Icc 0 (stop e)) :
    (Real.exp t)^4 * ‖D.B (D.M t)‖ ≤ A * (Real.exp t * e)^3 * √s := by
  have hr := Real.exp_pos t
  have h₁ := Real.one_le_exp_iff.mpr ht.1
  have hu : Real.exp t * e ≤ 1 := by
    rw [← le_div_iff₀ he.1, one_div]
    exact (Real.le_log_iff_exp_le (inv_pos.mpr he.1)).mp ht.2
  obtain ⟨hb, hc, hd, hf⟩ := h _ _ h₁ ⟨mul_pos hr he.1, hu⟩
  rw [read.1 t ht, P.rescale hr]
  unfold Products.scaled
  have hi := (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add hb hc)) ((norm_add_le _ _).trans (add_le_add hd hf)))
  exact (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

theorem Products.Odd.far (h : P.Odd s A) (he : e ∈ Ioc (0:ℝ) 1) (read : P.Reads D e) :
    (e⁻¹)^4 * √(e⁻¹) * ‖D.W‖ ≤ A * (s * √s) := by
  obtain ⟨hx, hy⟩ := h e⁻¹ 1 ((one_le_inv₀ he.1).mpr he.2) ⟨zero_lt_one, le_rfl⟩
  have he0 := he.1
  have hw := (norm_add_le _ _).trans (add_le_add hx hy)
  rw [show (e⁻¹)^2 * √(e⁻¹) * (e⁻¹)^2 = (e⁻¹)^4 * √(e⁻¹) by ring,
    show (e⁻¹)^2 * ((e⁻¹)^2 * √(e⁻¹)) = (e⁻¹)^4 * √(e⁻¹) by ring,
    ← smul_add, ← read.2, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.sqrt_one] at hw
  exact hw.trans_eq (by ring)

theorem Products.Vacuum.strict (h : P.Vacuum)
    (read : ∀ᶠ e in 𝓝[>] (0:ℝ), P.Reads (F e) e) : StrictM F := by
  intro t ht
  have hr := Real.exp_pos t
  obtain ⟨hb, hc, hd, hf⟩ := h _ (Real.one_le_exp_iff.mpr ht.le)
  have hl : (fun u => P.scaled (Real.exp t) u) =o[𝓝[>] 0] (fun u => u^3) :=
    (hb.sub hc).add (hd.add hf)
  have hu : Tendsto (fun e => Real.exp t * e) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hi : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    exact ⟨by simpa only [mul_zero] using hi.const_mul (Real.exp t),
      small.mono fun _ he => mul_pos hr he.1⟩
  have hv := ((ratio_of_little (small.mono fun _ he => pow_pos he.1 3) hl).comp hu).const_mul
    (1/2:ℝ)
  rw [mul_zero] at hv
  apply hv.congr'
  filter_upwards [read, Ioc_mem_nhdsGT (inv_pos.mpr hr)] with e hread he
  have ht' : t ≤ stop e := (Real.le_log_iff_exp_le (inv_pos.mpr he.1)).mpr
    ((le_inv_comm₀ hr he.1).mpr he.2)
  rw [hread.1 t ⟨ht.le, ht'⟩, P.rescale hr, mul_div_assoc]
  rfl

end Products

section High
omit [CompleteSpace E] [CompleteSpace H]
variable {X Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Z] [Module ℂ Z]
  {J : DottedSpin X Z} {y : X}

/-- Uniform C4 on each Casimir eigenspace used by B6. Constants can
depend on the component. The chosen point field is fixed across shells. -/
def SpinBounds (J : DottedSpin X Z) (R : ℝ → ℝ → X →ₗ[ℂ] H) (S : ℝ) : Prop :=
  ∀ (k : ℕ) (x : X), J.casimir x = (((k:ℂ)+3/2)*((k:ℂ)+5/2)) • x →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s e : ℝ, s ∈ Ioc (0:ℝ) S → e ∈ Ioc (0:ℝ) 1 →
      ‖R s e x‖ ≤ C * e^k * (e^2 * √e) * (s * √s)

variable {R : ℝ → ℝ → X →ₗ[ℂ] H}

theorem high_uniform (hy : J.High y) (b : SpinBounds J R S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s e : ℝ, s ∈ Ioc (0:ℝ) S → e ∈ Ioc (0:ℝ) 1 →
      ‖R s e y‖ ≤ A * (e^2 * √e) * (s * √s) := by
  obtain ⟨I, x, hx, hc⟩ := hy
  have hh := fun k hk => b k (x k) (hc k hk)
  choose! C hC hb using hh
  refine ⟨∑ k ∈ I, C k, Finset.sum_nonneg hC, ?_⟩
  intro s e hs he
  rw [hx, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro k hk
  have hs0 := hs.1
  have he0 := he.1
  have hck := hC k hk
  refine (hb k hk s e hs he).trans ?_
  have hpow : C k * e^k ≤ C k := mul_le_of_le_one_right hck (pow_le_one₀ he0.le he.2)
  gcongr

/-- Higher spins decay by the extra power e^k. Only the first allowed
spin, 3/2, needs the strict C5 input. -/
theorem high_strict (hy : J.High y) (b : SpinBounds J R S) (hs : s ∈ Ioc (0:ℝ) S)
    (h₀ : ∀ x, J.casimir x = ((3/2:ℂ)*(5/2)) • x →
      (fun e => R s e x) =o[𝓝[>] 0] (fun e => e^2 * √e)) :
    (fun e => R s e y) =o[𝓝[>] 0] (fun e => e^2 * √e) := by
  obtain ⟨I, x, hx, hc⟩ := hy
  rw [hx]
  simp only [map_sum]
  apply IsLittleO.sum (A := fun k e => R s e (x k))
  intro k hk
  by_cases hzero : k = 0
  · subst k
    exact h₀ _ (by simpa using hc 0 hk)
  obtain ⟨C, _, hC⟩ := b k (x k) (hc k hk)
  have id0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := ((id0.pow k).const_mul C).mul_const (s * √s)
  rw [zero_pow hzero, mul_zero, zero_mul] at hl
  have hd : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e^2 * √e := small.mono fun _ he =>
    mul_pos (pow_pos he.1 2) (Real.sqrt_pos.mpr he.1)
  refine little_of_ratio hd (squeeze_zero' ?_ ?_ hl)
  · exact hd.mono fun _ he => div_nonneg (norm_nonneg _) he.le
  · filter_upwards [small, hd] with e he hpos
    exact (div_le_iff₀ hpos).mpr ((hC s e hs he).trans_eq (by ring))

end High

omit [CompleteSpace E] [CompleteSpace H] in
theorem Costs.boost {P : Products H} (hc : D.Costs e s A) (he : e ∈ Ioc (0:ℝ) 1)
    (hm : P.Even s A) (hw : P.Odd s A) (hr : P.Reads D e) : D.Boost e s A :=
  ⟨hc, hm.motion he hr, hw.far he hr⟩

/-- Composed displacement estimate at fixed s. Only the unvaried
Z and Y and the four fixed-r products require vacuum improvements.
This theorem does not take an estimate of M, W, or an integral as input. -/
theorem from_products {P : Products H} (hA : 0 ≤ A) (hs : s ∈ Ioc (0:ℝ) S)
    (hm : P.Even s A) (hw : P.Odd s A)
    (family : ∀ᶠ e in 𝓝[>] (0:ℝ), P.Reads (F e) e ∧ (F e).Costs e s A ∧
      IntervalIntegrable (F e).M volume 0 (stop e)) :
    (∀ᶠ e in 𝓝[>] (0:ℝ),
      ‖(F e).B ((F e).radial e)‖ ≤ A * e^3 * √s ∧
      ‖(F e).W‖ ≤ A * (e^4 * √e) * (s * √s) ∧
      ‖(F e).error e‖ ≤ (2*A^2 + A^2*S^2 + A*S) * scale e * √s) ∧
    (P.Vacuum →
      (fun e => (F e).B (F e).Z) =o[𝓝[>] 0] (fun e => e^3) →
      (fun e => (F e).B (F e).Y) =o[𝓝[>] 0] (fun e => e^2 * √e) →
      ((fun e => (F e).B ((F e).radial e)) =o[𝓝[>] 0] (fun e => e^3)) ∧
      (fun e => (F e).error e) =o[𝓝[>] 0] scale) := by
  have hi : ∀ᶠ e in 𝓝[>] (0:ℝ), (F e).Inputs e s A := by
    filter_upwards [small, family] with e he hf
    exact ⟨hf.2.1.boost he hm hw hf.1, hf.2.2⟩
  constructor
  · filter_upwards [small, hi] with e he h
    exact ⟨h.integral he hA, h.endpoint he.1, h.uniform he hs hA⟩
  · intro hv hz hy
    have h : Strict F := ⟨hv.strict (family.mono fun _ hf => hf.1), hz, hy⟩
    exact ⟨h.m.integral hA hi, h.remainder hA hi⟩

section Assembly
variable {O V Z : Type} [Ring O] [Algebra ℂ O]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup Z] [Module ℂ Z]

/-- C6 on one circle. Given any set of retained samples, there is
one linear gradient per energy for all of them. The coarse conclusion
requires no strict hypothesis. An individual timelike read may then
use C5 at each fixed radius. All application data are requested only
at positive energies below the threshold, on the inverse test. -/
theorem displacement {ι : Type*} (z : ι → Z) (P : ι → Products H)
    (T : ι → ℝ → Terms E H) (a : ι → ℝ → Momentum → H) (g : ℝ → CompactTransfer)
    {v : ℂ} (w : Momentum) {e₀ : ℝ} (h₀ : 0 < e₀) (hv : v ≠ 0)
    (hs : s ∈ Ioc (0:ℝ) S) (hA : 0 ≤ A)
    (hm : ∀ i, (P i).Even s A) (hw : ∀ i, (P i).Odd s A)
    (patch : ∀ e ∈ Ioc (0:ℝ) (min e₀ 1), ∀ k ∈ tsupport (g e).f, |⟪k,w⟫_ℝ| ≤ 1)
    (source : ∀ e ∈ Ioc (0:ℝ) (min e₀ 1), ∀ d : CompactTransfer,
      tsupport d.f ⊆ tsupport (g e).f →
      (∀ k, d.f k = (g e).f k * (rootFactor v ⟪k,w⟫_ℝ)⁻¹) →
      ∃ C : Circle O E Z e, ∀ i, Continuous (a i e) ∧ (∃ c, ∀ x, ‖a i e x‖ ≤ c) ∧
        Nonempty ((T i e).Match V C (z i) v w (a i e) d) ∧
        (P i).Reads (T i e) e ∧ (T i e).Costs e s A) :
    ∃ L : ℝ → Z →ₗ[ℂ] E,
      (∀ e ∈ Ioc (0:ℝ) (min e₀ 1), ∀ i,
        offsetRead (a i e) 0 (g e) - (T i e).p (L e (z i)) = (T i e).error e ∧
        ‖(T i e).B ((T i e).radial e)‖ ≤ A * e^3 * √s ∧
        ‖(T i e).W‖ ≤ A * (e^4 * √e) * (s * √s) ∧
        ‖offsetRead (a i e) 0 (g e) - (T i e).p (L e (z i))‖ ≤
          (2*A^2 + A^2*S^2 + A*S) * scale e * √s) ∧
      ∀ i, (P i).Vacuum →
        (fun e => (T i e).B (T i e).Z) =o[𝓝[>] 0] (fun e => e^3) →
        (fun e => (T i e).B (T i e).Y) =o[𝓝[>] 0] (fun e => e^2 * √e) →
        ((fun e => (T i e).B ((T i e).radial e)) =o[𝓝[>] 0] (fun e => e^3)) ∧
        (fun e => offsetRead (a i e) 0 (g e) - (T i e).p (L e (z i))) =o[𝓝[>] 0] scale := by
  classical
  have build : ∀ e : ℝ, ∃ l : Z →ₗ[ℂ] E, e ∈ Ioc (0:ℝ) (min e₀ 1) → ∀ i,
      (T i e).Inputs e s A ∧ (P i).Reads (T i e) e ∧
      offsetRead (a i e) 0 (g e) - (T i e).p (l (z i)) = (T i e).error e := by
    intro e
    by_cases he : e ∈ Ioc (0:ℝ) (min e₀ 1)
    · have he' : e ∈ Ioc (0:ℝ) 1 := ⟨he.1, (le_min_iff.mp he.2).2⟩
      obtain ⟨d, hd, inv, root⟩ := (g e).divide hv w (patch e he)
      obtain ⟨C, hC⟩ := source e he d hd inv
      refine ⟨C.gradient he', fun _ i => ?_⟩
      obtain ⟨ha, ⟨c, hb⟩, ⟨m⟩, hr, hc⟩ := hC i
      refine ⟨m.inputs he' (hc.boost he' (hm i) (hw i) hr), hr, ?_⟩
      rw [← root]
      exact m.identity he' ha hb
    · exact ⟨0, fun h => (he h).elim⟩
  choose L hL using build
  refine ⟨L, ?_, ?_⟩
  · intro e he i
    have he' : e ∈ Ioc (0:ℝ) 1 := ⟨he.1, (le_min_iff.mp he.2).2⟩
    obtain ⟨hi, _, hi'⟩ := hL e he i
    refine ⟨hi', hi.integral he' hA, hi.endpoint he.1, ?_⟩
    rw [hi']
    exact hi.uniform he' hs hA
  · intro i hV hz hy
    have hsmall : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioc (0:ℝ) (min e₀ 1) :=
      Ioc_mem_nhdsGT (lt_min h₀ zero_lt_one)
    have hi := hsmall.mono fun e he => (hL e he i).1
    have strict : Strict (T i) := ⟨hV.strict (hsmall.mono fun e he => (hL e he i).2.1), hz, hy⟩
    refine ⟨strict.m.integral hA hi, (strict.remainder hA hi).congr' ?_ EventuallyEq.rfl⟩
    exact hsmall.mono fun e he => (hL e he i).2.2.symm

end Assembly

section Actions
omit [CompleteSpace E] [CompleteSpace H]
open scoped SchwartzMap ContDiff ENat

private theorem phase_norm : ‖descentPhase‖ = 1 := by
  have h := congrArg norm descentPhase_sq
  rw [norm_mul, Complex.norm_I] at h
  nlinarith [norm_nonneg descentPhase]

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {U : Submodule ℂ X} {P : ℝ → X →L[ℂ] X} (J : Superalgebra U)
  (cut : EnergyCut (J.P 0) P)

/-- For the even entries Z and M, the phased dotted commutator on
a two-sided block costs 4√e. Only the matrix element identity is used. -/
theorem operator_charge [CompleteSpace X] (he : 0 ≤ e) (hA : 4 ≤ A) (i : Fin 2)
    (T : Terms E (X →L[ℂ] X)) (x : E) (V : X →L[ℂ] X)
    (phase : T.q x = descentPhase • V)
    (move : ∀ u v : X, ⟪u, V v⟫_ℂ =
      ⟪(J.Q i (cut.core he u) : X), T.B x v⟫_ℂ -
      ⟪u, T.B x (J.bar i (cut.core he v))⟫_ℂ) :
    ‖T.q x‖ ≤ A * √e * ‖T.B x‖ := by
  rw [phase, show ‖descentPhase • V‖ = ‖descentPhase‖ * ‖V‖ from
    norm_smul descentPhase V, phase_norm, one_mul]
  have hv := J.bar_variation cut he he i (T.B x) V (z := 1)
    (by simp) (by simpa only [one_mul] using move)
  refine hv.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc
    _ = 4 * √e := by ring
    _ ≤ A * √e := mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _)

/-- After moving the timelike projection and using annihilation of
the vacuum, only the outgoing dotted charge remains. -/
theorem vacuum_charge (he : 0 ≤ e) (hA : 2 ≤ A) (i : Fin 2)
    (T : Terms E X) (x : E)
    (move : T.q x = descentPhase • (J.bar i (cut.core he (T.B x)) : X)) :
    ‖T.q x‖ ≤ A * √e * ‖T.B x‖ := by
  rw [move, norm_smul, phase_norm, one_mul]
  exact (J.on_cut cut he i (T.B x)).2.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg e)) (norm_nonneg _))

/-- Apply a smooth plateau to the translated Y block. The first
identity gives the multiplier for the derivative. Agreement of the
tested derivative with this convolution is a translation input. -/
theorem derivative_patch {χ : Momentum → ℂ} (smooth : ContDiff ℝ ∞ χ)
    (compact : HasCompactSupport χ) (h : Momentum →L[ℝ] ℝ) :
    ∃ g : 𝓢(Momentum, ℂ), ∀ e s : ℝ, 0 < e → 0 < s →
      (∀ k, (↑(e*s) : ℂ) * g ((e*s)⁻¹ • k) = χ ((e*s)⁻¹ • k) * (h k : ℂ)) ∧
      ∀ (T : Terms E H) (f : Momentum → H) (c : ℂ) (A : ℝ),
        (∫ x, ‖inverseKernel g x‖) ≤ A → ‖c‖ = 1 → Continuous f →
        (∀ x, ‖f x‖ ≤ ‖T.B T.Y‖) →
        T.p T.Y = c • ((↑(e*s) : ℂ) • (∫ x, inverseKernel g x •
          f (translateBy ((e*s)⁻¹ • ContinuousLinearMap.id ℝ Momentum) x))) →
        ‖T.p T.Y‖ ≤ A * (e*s) * ‖T.B T.Y‖ := by
  obtain ⟨g, hg⟩ := shell_derivative (Y := H) smooth compact h
  refine ⟨g, fun e s he hs => ⟨(hg _ (mul_pos he hs)).1, ?_⟩⟩
  intro T f c A hA hc hf hb hp
  rw [hp, norm_smul, hc, one_mul]
  refine ((hg _ (mul_pos he hs)).2 f _ hf hb).trans ?_
  rw [mul_comm A (e*s), mul_assoc (e*s) A]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (norm_nonneg (T.B T.Y)))
    (mul_pos he hs).le

end Actions


#print axioms XuGap.Displace.Terms.Inputs.point
#print axioms XuGap.Displace.Terms.Inputs.mass_le
#print axioms XuGap.Displace.Terms.StrictM.mass_zero
#print axioms XuGap.Displace.Terms.Inputs.integral
#print axioms XuGap.Displace.Terms.StrictM.integral
#print axioms XuGap.Displace.Terms.Inputs.endpoint
#print axioms XuGap.Displace.Terms.Inputs.derivative
#print axioms XuGap.Displace.Terms.Inputs.powers
#print axioms XuGap.Displace.Terms.Inputs.uniform
#print axioms XuGap.Displace.Terms.Strict.remainder
#print axioms XuGap.Displace.Terms.shells
#print axioms XuGap.Displace.Terms.Match.inputs
#print axioms XuGap.Displace.Terms.Match.identity
#print axioms XuGap.Displace.Terms.divided
#print axioms XuGap.Displace.Terms.Strict.tested
#print axioms XuGap.Displace.Terms.Products.rescale
#print axioms XuGap.Displace.Terms.Products.Even.motion
#print axioms XuGap.Displace.Terms.Products.Odd.far
#print axioms XuGap.Displace.Terms.Products.Vacuum.strict
#print axioms XuGap.Displace.Terms.high_uniform
#print axioms XuGap.Displace.Terms.high_strict
#print axioms XuGap.Displace.Terms.Costs.boost
#print axioms XuGap.Displace.Terms.from_products
#print axioms XuGap.Displace.Terms.displacement
#print axioms XuGap.Displace.Terms.operator_charge
#print axioms XuGap.Displace.Terms.vacuum_charge
#print axioms XuGap.Displace.Terms.derivative_patch

end Terms
end XuGap.Displace
