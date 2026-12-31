import ChargeLimit.Smear
import ChargeLimit.Accretive
import ChargeLimit.Exponential

/-! Characters that see at least one smooth compact smearing are
ordinary continuous characters with four real frequencies. Singular
characters of the abstract translation group are allowed throughout. -/
noncomputable section
open Paper Filter MeasureTheory WeakDual Complex
open scoped Topology InnerProductSpace
namespace ChargeLimit.Spectral.Rep
open Physical
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : Rep H)

def axis (μ : Fin 4) (t : ℝ) : X := t • EuclideanSpace.single μ 1

def B (f : Test) (μ : Fin 4) := I • R.A (partialTest f μ)

lemma differ (L : R.algebra →L[ℂ] ℂ) {f : Test} (hf : HasCompactSupport (⇑f)) (μ : Fin 4) :
    HasDerivAt (fun t => L (R.unitary (axis μ t) * R.A f))
      (-L (R.A (partialTest f μ))) 0 := by
  have hd := shift_derivative (L.comp R.A) hf μ
  simp only [ContinuousLinearMap.comp_apply,forward,translate] at hd
  exact hd

lemma axis_wave (φ : R.Character) {f : Test} (hf : HasCompactSupport (⇑f))
    (hn : φ (R.A f) ≠ 0) (μ : Fin 4) :
    ∃ p : ℝ, φ (R.B f μ) = p * φ (R.A f) ∧
      ∀ t : ℝ, φ (R.unitary (axis μ t)) = exp (I*p*t) := by
  let g (t : ℝ) := φ (R.unitary (axis μ t))
  have h₀ : g 0 = 1 := by simp [g,axis,unitary_zero]
  have ha (s t : ℝ) : g (s+t) = g s * g t := by simp only [g,axis,add_smul,unitary_add,map_mul]
  have hu (t : ℝ) : g t * star (g t) = 1 := by
    unfold g
    rw [← map_star,← unitary_neg,← map_mul,← unitary_add,add_neg_cancel,unitary_zero,map_one]
  have hd : HasDerivAt g (-φ (R.A (partialTest f μ)) / φ (R.A f)) 0 := by
    have ht : HasDerivAt (fun t => φ (R.unitary (axis μ t) * R.A f))
        (-φ (R.A (partialTest f μ))) 0 := R.differ φ.val hf μ
    simpa only [map_mul,mul_div_cancel_right₀ _ hn] using ht.div_const (φ (R.A f))
  obtain ⟨p,hp,he⟩ := exponential h₀ ha hu hd
  refine ⟨p,?_,he⟩
  rw [div_eq_iff hn] at hp
  rw [B,map_smul,smul_eq_mul,neg_eq_iff_eq_neg.mp hp]
  rw [mul_neg,← mul_assoc,← mul_assoc,I_mul_I]
  ring

def Wave (φ : R.Character) (p : Fin 4 → ℝ) : Prop :=
  ∀ x : X, φ (R.unitary x) = exp (I * lorentzForm p x)

lemma wave (φ : R.Character) {f : Test} (hf : HasCompactSupport (⇑f))
    (hn : φ (R.A f) ≠ 0) :
    ∃ p : Fin 4 → ℝ, R.Wave φ p ∧
      ∀ μ, φ (R.B f μ) = (metric μ * p μ : ℝ) * φ (R.A f) := by
  choose q hq he using R.axis_wave φ hf hn
  let p μ := metric μ * q μ
  have hm (μ) : metric μ * p μ = q μ := by simp [p,metric]; split <;> ring
  refine ⟨p,?_,fun μ => by rw [hm,hq]⟩
  intro x
  have hs (s : Finset (Fin 4)) :
      φ (R.unitary (∑ μ ∈ s, axis μ (x μ))) =
        exp (I * ((∑ μ ∈ s, metric μ * p μ * x μ : ℝ) : ℂ)) := by
    induction s using Finset.induction_on with
    | empty => simp [unitary_zero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,unitary_add,map_mul,he,ih,ofReal_add,
        mul_add,exp_add,hm,ofReal_mul,← mul_assoc]
  have ht : (∑ μ, axis μ (x μ)) = x := by
    ext i
    simp [axis,Pi.single_apply]
  specialize hs Finset.univ
  rwa [ht] at hs

end ChargeLimit.Spectral.Rep
