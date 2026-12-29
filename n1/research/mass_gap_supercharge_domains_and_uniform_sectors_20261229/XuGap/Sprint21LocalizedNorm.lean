import XuGap.Sprint21SpectralMixture
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Localized section tests for the essential uniform norm

Testing on every measurable restriction of a countable fundamental
sequence recovers the sharp fiber operator bound from a global bound.
There is no fiber-weight denominator. All norm identities are derived
from the spectral law on the whole momentum space.
-/

noncomputable section
namespace XuGap.Sprint21
open MeasureTheory Filter Set
open scoped ENNReal

def mass {E : Type*} [Norm E] (x : E) := ENNReal.ofReal (‖x‖^2)

theorem mass_le {E : Type*} [NormedAddCommGroup E] {x y : E} {b : ℝ} (hb : 0 ≤ b) :
    mass x ≤ ENNReal.ofReal (b^2) * mass y ↔ ‖x‖ ≤ b * ‖y‖ := by
  unfold mass
  rw [← ENNReal.ofReal_mul (sq_nonneg b), ← mul_pow,
    ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
  exact ⟨fun h => le_of_sq_le_sq h (by positivity),
    fun h => pow_le_pow_left₀ (norm_nonneg _) h 2⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι κ : Type} {Λ : Type*} [MeasurableSpace Λ]
variable {J : JointSpectrum H} {μ : Measure Λ} {F : Λ → Fiber ι κ}

theorem whole_mass (S : JointSpectrum H) (v : H) : S.μ v univ = mass v := by
  letI := S.finite v
  have h := S.square (f := fun _ => 1) ⟨measurable_const,1,by simp⟩ v
  rw [S.one, ContinuousLinearMap.one_apply] at h
  have hv : ‖v‖^2 = (S.μ v univ).toReal := by
    simpa [measureReal_def] using h
  rw [mass,hv,ENNReal.ofReal_toReal (measure_ne_top _ _)]

variable (r : Disintegration J μ F)

theorem section_mass (v : H) : mass v = ∫⁻ t, mass (r.sections v t) ∂μ := by
  simpa only [whole_mass] using r.law v univ MeasurableSet.univ

theorem section_measurable (v : H) : AEMeasurable (fun t => mass (r.sections v t)) μ := by
  simpa only [whole_mass] using r.measurable v univ MeasurableSet.univ

/-- Standard measurable-field properties left to the physical registration. -/
def Localizes (v w : H) (B : Set Λ) : Prop :=
  ∀ᵐ t ∂μ, (t ∈ B → r.sections w t = r.sections v t) ∧
    (t ∉ B → r.sections w t = 0)

structure FullSections : Prop where
  dense : ∃ v : ℕ → H, ∀ᵐ t ∂μ, DenseRange (fun n => r.sections (v n) t)
  restrict : ∀ v : H, ∀ B : Set Λ, MeasurableSet B → ∃ w, Localizes r v w B

def Acts (T : H →L[ℂ] H) (U : (t : Λ) → (F t).H →L[ℂ] (F t).H) : Prop :=
  ∀ v : H, ∀ᵐ t ∂μ, r.sections (T v) t = U t (r.sections v t)

variable {r}

theorem local_mass {v w : H} {B : Set Λ} (hb : MeasurableSet B)
    (h : Localizes r v w B) : mass w = ∫⁻ t in B, mass (r.sections v t) ∂μ := by
  rw [section_mass r w, ← lintegral_indicator hb]
  apply lintegral_congr_ae
  filter_upwards [h] with t ht
  by_cases hx : t ∈ B
  · rw [indicator_of_mem hx, ht.1 hx]
  · simp [indicator,hx,ht.2 hx,mass]

variable {T : H →L[ℂ] H} {U : (t : Λ) → (F t).H →L[ℂ] (F t).H}

theorem local_action {v w : H} {B : Set Λ} (ht : Acts r T U)
    (h : Localizes r v w B) : Localizes r (T v) (T w) B := by
  filter_upwards [ht v,ht w,h] with t hv hw hloc
  rw [hv,hw]
  exact ⟨fun hx => by rw [hloc.1 hx],fun hx => by rw [hloc.2 hx,map_zero]⟩

theorem op_norm_iff [SigmaFinite μ] (full : FullSections r) (ht : Acts r T U)
    {b : ℝ} (hb : 0 ≤ b) : ‖T‖ ≤ b ↔ ∀ᵐ t ∂μ, ‖U t‖ ≤ b := by
  constructor
  · intro h
    obtain ⟨v,hd⟩ := full.dense
    have at_v (x : H) : ∀ᵐ t ∂μ, ‖U t (r.sections x t)‖ ≤ b * ‖r.sections x t‖ := by
      have hle : (fun t => mass (r.sections (T x) t)) ≤ᵐ[μ]
          fun t => ENNReal.ofReal (b^2) * mass (r.sections x t) := by
        apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ (section_measurable r (T x))
        intro B hB _
        obtain ⟨w,hw⟩ := full.restrict x B hB
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← local_mass hB hw, ← local_mass hB (local_action ht hw)]
        exact (mass_le hb).mpr (T.le_of_opNorm_le h w)
      filter_upwards [hle,ht x] with t hmass heq
      rw [← heq]
      exact (mass_le hb).mp hmass
    filter_upwards [hd,ae_all_iff.mpr (fun n => at_v (v n))] with t hdense htest
    apply (U t).opNorm_le_bound hb
    intro y
    exact hdense.induction_on y (isClosed_le (U t).continuous.norm
      (continuous_const.mul continuous_norm)) htest
  · intro h
    apply T.opNorm_le_bound hb
    intro v
    rw [← mass_le hb,section_mass r (T v),section_mass r v,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ht v,h] with t heq hnorm
    rw [heq]
    exact (mass_le hb).mpr ((U t).le_of_opNorm_le hnorm _)

variable [Fintype ι] [Nonempty ι]

/-- Both sides are literal two-sided compressions on the registered spectra. -/
theorem hook_norm_iff [SigmaFinite μ] (full : FullSections r) (A : ι → H →L[ℂ] H)
    (e : ℝ) (acts : ∀ i, Acts r (block J A i e) (fun t => (F t).D i e))
    {b : ℝ} (hb : 0 ≤ b) :
    magnitude (block J A) e ≤ b ↔ ∀ᵐ t ∂μ, magnitude (F t).D e ≤ b := by
  constructor
  · intro h
    have hi i := (op_norm_iff full (acts i) hb).mp ((le_magnitude _ _ i).trans h)
    filter_upwards [ae_all_iff.mpr hi] with t ht
    exact (Finset.sup'_le_iff Finset.univ_nonempty _).mpr (fun i _ => ht i)
  · intro h
    refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr ?_
    intro i _
    apply (op_norm_iff full (acts i) hb).mpr
    filter_upwards [h] with t ht using (le_magnitude (F t).D e i).trans ht

omit [Fintype ι] [Nonempty ι] in
/-- Composition on one and the same system of vector sections. -/
theorem Acts.mul {T' : H →L[ℂ] H} {U' : (t : Λ) → (F t).H →L[ℂ] (F t).H}
    (h : Acts r T U) (h' : Acts r T' U') : Acts r (T*T') (fun t => U t * U' t) := by
  intro v
  filter_upwards [h (T' v), h' v] with t ht ht'
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ht, ht']

variable [Fintype κ] [Nonempty κ]

/-- Fixed common cost data determine a positive numerical tolerance
before choosing e. This version tests one global operator norm only. -/
theorem global_test [SigmaFinite μ] (full : FullSections r) (A : ι → H →L[ℂ] H)
    (acts : ∀ i, Acts r (A i) (fun t => (F t).hook i)) (c : Costs)
    {a N : ℕ} (ha : 2 ≤ a) (hN : 25 ≤ N) (hm : 2*c.m < N)
    (hr : 24*a ≤ (a-1)*N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e →
      Acts r (J.cut e) (fun t => (F t).J.cut e) →
      (∀ᵐ t ∂μ, Inputs (F t) e c) →
      magnitude (block J A) e ≤ δ * e^5 →
      (∀ᵐ t ∂μ, Gap (F t) (e/4)) ∧ J.cut (e/4) = J.cut 0 ∧
      (∀ v, J.cut (e/4) v = v ↔ ∀ᵐ t ∂μ, r.sections v t ∈
        Submodule.span ℂ ({(F t).Ω} : Set (F t).H)) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (e/4)^2 ≤ p.1^2 - ‖p.2‖^2 := by
  obtain ⟨δ,hδ,h⟩ := common_cut μ F c ha hN hm hr
  refine ⟨δ,hδ,?_⟩
  intro e he cut data small
  have hact : ∀ i, Acts r (block J A i e) (fun t => (F t).D i e) :=
    fun i => (cut.mul (acts i)).mul cut
  have gap := h e he data ((hook_norm_iff full A e hact (by positivity)).mp small)
  exact ⟨gap,mixture_at r (by positivity) gap⟩

end XuGap.Sprint21

#print axioms XuGap.Sprint21.mass_le
#print axioms XuGap.Sprint21.whole_mass
#print axioms XuGap.Sprint21.section_mass
#print axioms XuGap.Sprint21.section_measurable
#print axioms XuGap.Sprint21.local_mass
#print axioms XuGap.Sprint21.local_action
#print axioms XuGap.Sprint21.op_norm_iff
#print axioms XuGap.Sprint21.hook_norm_iff
#print axioms XuGap.Sprint21.Acts.mul
#print axioms XuGap.Sprint21.global_test
