import ChargeLimit.LogWeights
import ChargeLimit.SingleScale
import ChargeLimit.OnePoint

/-! One raw two-point observable, at one fixed shape. Under the
hypotheses below no separate vacuum subtraction, four-point
asymptotic, or continuation of a scaling limit is needed. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.Ordered
open Physical

def samplePair (m : Word → ℂ) (f : Test) (b s : ℝ) : ℂ :=
  (weightLog b s:ℂ) * m (pairWord (dilate s f))

def sampleConnected (m : Word → ℂ) (f : Test) (b s : ℝ) : ℂ :=
  (weightLog b s:ℂ) * connected m (mirror (dilate s f)) (dilate s f)

def LogSample (m : Word → ℂ) (f : Test) (b : ℝ) : Prop :=
  ∃ (r : ℕ → ℝ) (c : ℂ), Tendsto r atTop (𝓝[>] 0) ∧ c ≠ 0 ∧
    Tendsto (fun n => samplePair m f b (r n)) atTop (𝓝 c)

variable {T : QuantumTheory} (W : IsWightman T) {b : ℝ} {f : Test}

lemma volume_negligible (hb : b < 8) :
    Tendsto (fun s : ℝ => (weightLog b s:ℂ) * (s:ℂ)^8) (𝓝[>] 0) (𝓝 0) := by
  have ht := (Complex.continuous_ofReal.tendsto _).comp (log_with_power (sub_pos.mpr hb))
  rw [Complex.ofReal_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Function.comp_apply,← Complex.ofReal_pow,← Complex.ofReal_mul,weightLog,mul_assoc,
    ← Real.rpow_natCast s 8,← Real.rpow_add hs]
  rw [show -b + ((8:ℕ):ℝ) = 8-b by push_cast; ring]

lemma sample_subtraction (hb : b < 8) :
    Tendsto (fun s => samplePair (vacuumNumber (kin W)) f b s -
      sampleConnected (vacuumNumber (kin W)) f b s) (𝓝[>] 0) (𝓝 0) := by
  let m := vacuumNumber (kin W)
  have ht := (volume_negligible hb).mul_const (m [(.bilinear false,mirror f)] * m [(.bilinear true,f)])
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [sampleConnected,samplePair,connected_diagonal W hs,mul_sub,sub_sub_cancel,mul_assoc]

lemma diagonal_of_sample (hb : b < 8)
    (h : LogSample (vacuumNumber (kin W)) f b) :
    DiagonalRunning (vacuumNumber (kin W)) f := by
  obtain ⟨r,c,hr,hc,ht⟩ := h
  have hu := ht.sub ((sample_subtraction W (f:=f) hb).comp hr)
  simp only [Function.comp_def,sub_sub_cancel,sub_zero,sampleConnected] at hu
  constructor
  · obtain ⟨n,hn,hp⟩ := ((hr.eventually self_mem_nhdsWithin).and
      (hu.eventually (isOpen_ne.mem_nhds hc))).exists
    exact ⟨r n,hn,fun he => hp (by rw [he,mul_zero])⟩
  intro d z hz h
  refine log_excludes_power hr hc hu d z hz ?_
  refine (h.comp hr).congr' ?_
  filter_upwards [hr.eventually self_mem_nhdsWithin] with n hn
  rw [Function.comp_apply,magnify,dilate_mirror hn]

theorem LogSample.running (hi : (∫ x, f x) ≠ 0) (hb : b < 8)
    (h : LogSample (vacuumNumber (kin W)) f b) : RunningTwoPoint (vacuumNumber (kin W)) :=
  running_of_diagonal W hi (diagonal_of_sample W hb h)

theorem LogSample.interacting (a : Supersymmetry T)
    (hi : (∫ x, f x) ≠ 0) (hb : b < 8) (h : LogSample (vacuumNumber (kin W)) f b) :
    Interacting T := (interacting_iff_two W a).mpr (h.running W hi hb)

end ChargeLimit.Ordered
