import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import MassGapBootstrap

/-!
# Energy transfer by the time derivative of the compact test

Xu, §7 and Appendix E.2. On two bounded energy intervals, differentiation
of a translated block is the Sylvester operator multiplied by i R.
This gives the high-transfer estimate without a Fourier partition.
-/

noncomputable section

open MeasureTheory Measure Filter Topology

open scoped InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem op_smul (z : ℂ) (U : H →L[ℂ] H) :
    ‖z • U‖ = ‖z‖ * ‖U‖ := norm_smul z U

omit [CompleteSpace H] in
/-- The high energy operator is extended on the complementary subspace with
the same lower bound. The low energy operator can be extended by zero. -/
theorem separated_block (A B U : H →L[ℂ] H) {a b h : ℝ}
    (ha : ∀ v, a * ‖v‖ ≤ ‖A v‖) (hb : ‖B‖ ≤ b) (hg : h ≤ a - b) (hh : 0 ≤ h) :
    h * ‖U‖ ≤ ‖A * U - U * B‖ := by
  have hb' := (norm_nonneg B).trans hb
  have ha' : 0 ≤ a := by linarith
  have hAU : a * ‖U‖ ≤ ‖A * U‖ := by
    rcases ha'.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      exact norm_nonneg _
    rw [mul_comm, ← le_div_iff₀ h0]
    apply U.opNorm_le_bound (by positivity)
    intro v
    rw [div_mul_eq_mul_div, le_div_iff₀ h0, mul_comm _ a]
    exact (ha (U v)).trans ((A * U).le_opNorm v)
  have hUB := (norm_mul_le U B).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg U))
  have htr := norm_sub_norm_le (A * U) (U * B)
  nlinarith [mul_le_mul_of_nonneg_right hg (norm_nonneg U)]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsAddHaarMeasure ν]

/-- The test and its derivatives in one fixed direction, in dilated coordinates. -/
structure Profiles (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (v : X) where
  f : ℕ → X → ℂ
  cont : ∀ k, Continuous (f k)
  supp : ∀ k, HasCompactSupport (f k)
  diff : ∀ k x, HasLineDerivAt ℝ (f k) (f (k+1) x) x v

variable {v : X}

/-- Bochner integration is used only for bounded energy blocks. -/
def smear (R : ℝ) (f : X → ℂ) (U : X → H →L[ℂ] H) : H →L[ℂ] H :=
  ((R^4 : ℝ) : ℂ) • ∫ x, f x • U x ∂ν

omit [CompleteSpace H] [FiniteDimensional ℝ X] in
theorem smear_bound (R : ℝ) (p : Profiles X v) (k : ℕ) (U : X → H →L[ℂ] H)
    {M : ℝ} (hu : ∀ x, ‖U x‖ ≤ M) :
    ‖smear ν R (p.f k) U‖ ≤ R^4 * (∫ x, ‖p.f k x‖ ∂ν) * M := by
  have h := ((p.cont k).norm.integrable_of_hasCompactSupport (p.supp k).norm (μ := ν)).mul_const M
  unfold smear
  rw [op_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ R^4), mul_assoc,
    ← integral_mul_const]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le h ?_) (by positivity)
  filter_upwards with x
  rw [op_smul]
  exact mul_le_mul_of_nonneg_left (hu x) (norm_nonneg _)

theorem smear_ibp (R : ℝ) (p : Profiles X v) (k : ℕ) (U : X → H →L[ℂ] H)
    (D : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
    (hU : Continuous U) (hd : ∀ x, HasLineDerivAt ℝ U (D (U x)) x v) :
    D (smear ν R (p.f k) U) = -smear ν R (p.f (k+1)) U := by
  have ints (j : ℕ) (G : X → H →L[ℂ] H) (hc : Continuous G) :
      Integrable (fun x => p.f j x • G x) ν :=
    ((p.cont j).smul hc).integrable_of_hasCompactSupport ((p.supp j).smul_right)
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.lsmul ℝ ℂ)
    (ints (k+1) U hU) (ints k (fun x => D (U x)) (D.continuous.comp hU))
    (ints k U hU) (fun x _ => p.diff k x) (fun x _ => hd x)
  change (∫ x, p.f k x • D (U x) ∂ν) = -∫ x, p.f (k+1) x • U x ∂ν at h
  unfold smear
  rw [map_smul, ← D.integral_comp_comm (ints k U hU)]
  simp_rw [map_smul]
  rw [h, smul_neg]

/-- The derivative in dilated coordinates. -/
def timeAction (R : ℝ) (A B : H →L[ℂ] H) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  (Complex.I * (R : ℂ)) •
    (ContinuousLinearMap.mul ℂ _ A - (ContinuousLinearMap.mul ℂ _).flip B)

omit [CompleteSpace H] in
theorem timeAction_norm (R : ℝ) (A B U : H →L[ℂ] H) (hr : 0 ≤ R) :
    ‖timeAction R A B U‖ = R * ‖A * U - U * B‖ := by
  change ‖(Complex.I * (R : ℂ)) • (A * U - U * B)‖ = _
  rw [op_smul]
  rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hr, one_mul]

/-- A single bounded-energy block of a translated field. No bound for a
smeared transfer or for a derivative of the field is assumed. -/
def TranslatedBlock (v : X) (R M h : ℝ) (U : X → H →L[ℂ] H) : Prop :=
  Continuous U ∧ (∀ x, ‖U x‖ ≤ M) ∧
    ∃ (A B : H →L[ℂ] H) (a b : ℝ), (∀ w, a * ‖w‖ ≤ ‖A w‖) ∧ ‖B‖ ≤ b ∧
      h ≤ a - b ∧ ∀ x, HasLineDerivAt ℝ U (timeAction R A B (U x)) x v

theorem transfer (p : Profiles X v) (k : ℕ) {U : X → H →L[ℂ] H}
    {R M h : ℝ} (hr : 0 ≤ R) (hh : 0 ≤ h) (block : TranslatedBlock v R M h U) :
    (R * h)^k * ‖smear ν R (p.f 0) U‖ ≤ R^4 * (∫ x, ‖p.f k x‖ ∂ν) * M := by
  obtain ⟨hU,hu,A,B,a,b,ha,hb,hg,hd⟩ := block
  refine le_trans ?_ (smear_bound ν R p k U hu)
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ih (by positivity)) ?_
    rw [mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (separated_block A B _ ha hb hg hh) hr) ?_
    rw [← timeAction_norm R A B _ hr, smear_ibp ν R p k U _ hU hd, norm_neg]

theorem transfer_sum {ι : Type*} [Fintype ι] (p : ι → Profiles X v) (k : ℕ)
    {U : ι → X → H →L[ℂ] H} {R M h : ℝ} (hr : 0 ≤ R) (hh : 0 ≤ h)
    (block : ∀ i, TranslatedBlock v R M h (U i)) :
    (R * h)^k * ‖∑ i, smear ν R ((p i).f 0) (U i)‖ ≤
      R^4 * (∑ i, ∫ x, ‖(p i).f k x‖ ∂ν) * M := by
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => transfer ν (p i) k hr hh (block i)

end XuGap
