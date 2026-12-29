import MovingChoice
import SeaEnvelope

/-! Joint sharp error, on all prescribed ordinary slots at once.
The dominating function is common to every partition and flag choice. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open MeasureTheory XuGap.PositiveHistory XuGap.OriginalMeasure
variable (s : ActualU1ResidualStage) {Ω τ : Type*} [MeasurableSpace Ω] [DecidableEq τ]
  (ν : Measure Ω) (links : Ω → s.reference.gaugeConfig)
  (d : ℕ)
  (z : Ω → Fin (2*d) → s.reference.slots → ℂ)
  (F : Ω → Fine s.reference.geometry.n →ₗ[ℂ] Fine s.reference.geometry.n)

def readRows (ω : Ω) (j : Fin (2*d)) := row (F ω (column (z ω j)))

def price (s : ActualU1ResidualStage) (d : ℕ) (W R : ℝ) : ℝ :=
  rowFactor s d W (5*R) * ((2*d : ℕ) * R)

omit [MeasurableSpace Ω] in
theorem flagged_bound
    {m : ℕ} (B : Ω → Fine s.reference.geometry.n →ₗ[ℂ] Fine m)
    (hρ : 0 < s.rho)
    {W R a : ℝ} (hW : 0 ≤ W) (hR : 0 ≤ R) (ha : 0 ≤ a)
    (ω : Ω) (had : gaugeDensity s.reference.beta (links ω) ≠ 0)
    (hF : Readable (links ω) (B ω) s.mass a (F ω))
    (hz : ∀ j, rowSize (z ω j) ≤ R)
    (k : Plan d → Ω → ℝ → Fin (2*d) → Fin (2*d) → Bool × Bool)
    (cell : Plan d → Ω → (Fin d → ℝ) → τ)
    (w : Plan d → Ω → (Fin d → ℝ) → ℂ) (t : Ω → Finset τ)
    (hc : ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
      cell p ω f ∈ t ω)
    (hw : ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
      ‖w p ω f‖ ≤ W) :
    flagError s links d z (readRows s d z F) k cell w t ω ≤ price s d W R * a := by
  let z' := readRows s d z F
  have ht (j) : rowSize (z ω j) ≤ 5*R ∧ rowSize (z' ω j) ≤ 5*R :=
    ⟨by linarith [hz j],(hF.2.2 _).1.trans (by linarith [hz j])⟩
  refine (dominates s links d z z' hρ hW ω had ht k cell w t hc hw).trans ?_
  have hd (j) : rowDifference s links d z z' j ω ≤ a*R :=
    (hF.2.2 (z ω j)).2.trans (mul_le_mul_of_nonneg_left (hz j) ha)
  unfold rowEnvelope
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ (a*R) (fun j _ => hd j))
    (factor_nonneg s d hW (show 0 ≤ 5*R by positivity))).trans_eq ?_
  rw [nsmul_eq_mul,card_univ,Fintype.card_fin,price]
  ring

omit [MeasurableSpace Ω] in
theorem rate_nonneg {h : ℝ} (hh : 0 < h) (E : Set Ω) (ω : Ω) :
    0 ≤ rate s h E ω := by
  have h0 := residual_mass_nonneg s
  unfold rate
  split <;> positivity

theorem integrated_price [IsProbabilityMeasure ν] (E : Set Ω) (hE : MeasurableSet E)
    {h W R e : ℝ} (hh : 0 < h) (hW : 0 ≤ W) (hR : 0 ≤ R) (he : ν.real E ≤ e) :
    Integrable (fun ω => price s d W R * rate s h E ω) ν ∧
    (∫ ω, price s d W R * rate s h E ω ∂ν) ≤ price s d W R * (2/h + e/s.mass) := by
  classical
  have hm := residual_mass_nonneg s
  have hK : 0 ≤ price s d W R :=
    mul_nonneg (factor_nonneg s d hW (by positivity)) (by positivity)
  have hr : Integrable (rate s h E) ν := by
    exact Integrable.piecewise hE (integrable_const (1/s.mass)) (integrable_const (2/h))
  refine ⟨hr.const_mul _,?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hK
  let G := E.indicator (fun _ => 1/s.mass)
  have hg : Integrable G ν := (integrable_const _).indicator hE
  have hb : rate s h E ≤ᶠ[ae ν] fun ω => 2/h + G ω := by
    apply Filter.Eventually.of_forall
    intro ω
    dsimp only
    by_cases ht : ω ∈ E
    · rw [rate,if_pos ht,show G ω = 1/s.mass from Set.indicator_of_mem ht _]
      exact le_add_of_nonneg_left (by positivity)
    · simp [rate,G,ht]
  refine (integral_mono_ae hr ((integrable_const _).add hg) hb).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hg,integral_const,measureReal_univ_eq_one,one_smul]
  unfold G
  rw [integral_indicator hE,setIntegral_const,smul_eq_mul,mul_one_div]
  exact add_le_add_left (div_le_div_of_nonneg_right he hm) _

theorem joint_price
    {m : ℕ} (B : Ω → Fine s.reference.geometry.n →ₗ[ℂ] Fine m)
    (hl : Measurable links)
    (hp : Measure.map links ν = linkMeasure s.reference.geometry.n)
    (hρ : 0 < s.rho) {W R e h : ℝ} (hh : 0 < h) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (E : Set Ω) (hE : MeasurableSet E)
    (he : (sea s.reference ν links s.mass).real E ≤ e)
    (hF : ∀ᵐ ω ∂sea s.reference ν links s.mass,
      Readable (links ω) (B ω) s.mass (rate s h E ω) (F ω))
    (hz : ∀ ω j, rowSize (z ω j) ≤ R)
    (k : Plan d → Ω → ℝ → Fin (2*d) → Fin (2*d) → Bool × Bool)
    (cell : Plan d → Ω → (Fin d → ℝ) → τ)
    (w : Plan d → Ω → (Fin d → ℝ) → ℂ) (t : Ω → Finset τ)
    (hc : ∀ ω, ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
      cell p ω f ∈ t ω)
    (hw : ∀ ω, ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
      ‖w p ω f‖ ≤ W) :
    let law := sea s.reference ν links s.mass
    let Y := flagError s links d z (readRows s d z F) k cell w t
    let G := fun ω => price s d W R * rate s h E ω
    Integrable G law ∧ (∀ᵐ ω ∂law, ‖Y ω‖ ≤ G ω) ∧
    (∫ ω, G ω ∂law) ≤ price s d W R * (2/h + e/s.mass) ∧
    (AEStronglyMeasurable Y law → Integrable Y law ∧
      (∫ ω, Y ω ∂law) ≤ price s d W R * (2/h + e/s.mass)) := by
  haveI := stage_probability s ν links hl hp hρ
  have hg := integrated_price s _ d E hE hh hW hR he
  let law := sea s.reference ν links s.mass
  let Y := flagError s links d z (readRows s d z F) k cell w t
  let G := fun ω => price s d W R * rate s h E ω
  have hbound : ∀ᵐ ω ∂law, ‖Y ω‖ ≤ G ω := by
    filter_upwards [stage_admitted s ν links hl,hF] with ω ha hf
    have h0 : 0 ≤ Y ω := sum_nonneg (fun _ _ => norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg h0]
    exact flagged_bound s links d z F B hρ hW hR (rate_nonneg s hh E ω)
      ω ha hf (hz ω) k cell w t (hc ω) (hw ω)
  refine ⟨hg.1,hbound,hg.2,fun hi => ?_⟩
  have hy : Integrable Y law := hg.1.mono' hi hbound
  refine ⟨hy,(integral_mono_ae hy hg.1 ?_).trans hg.2⟩
  filter_upwards [hbound] with ω h0
  exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at h0)

#print axioms XuGap.MovingObserver.flagged_bound
#print axioms XuGap.MovingObserver.rate_nonneg
#print axioms XuGap.MovingObserver.integrated_price
#print axioms XuGap.MovingObserver.joint_price

end XuGap.MovingObserver
