import SelectedSector.SpectralRead

/-! Multiplying a test by an arbitrary translation phase closes the
induction under products. In particular, no separate polynomial,
cutoff or momentum reading is assumed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
    {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ}
    {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    {T : ∀ l, JointSpectrum (K l)} {x y : H} {v : ∀ l, K l}
    {f g : FourMomentum → ℂ}

def TranslatedRead (μ : Measure Λ) (S : JointSpectrum H) (T : ∀ l, JointSpectrum (K l))
    (x y : H) (v : ∀ l, K l) (g : FourMomentum → ℂ) : Prop :=
  ∀ a, SpectralRead μ S T x y v (fun p => translationWave a p * g p)

theorem Modes.against (hf : Modes f) (hv : Integrable (fun l => ‖v l‖^2) μ)
    (hg : BoundedSymbol g) (h : TranslatedRead μ S T x y v g) :
    TranslatedRead μ S T x y v (fun p => f p * g p) := by
  induction hf generalizing g with
  | wave z =>
    intro a
    simpa only [translationWave_add,mul_assoc] using h (a+z)
  | const c =>
    intro a
    simp only [mul_left_comm (translationWave a _) c]
    exact (h a).scale ((translationWave_bounded a).product hg) c
  | add h₁ h₂ i₁ i₂ =>
    intro a
    simp only [add_mul,mul_add]
    exact (i₁ hg h a).add ((translationWave_bounded a).product (h₁.bounded.product hg))
      ((translationWave_bounded a).product (h₂.bounded.product hg)) (i₂ hg h a)
  | mul h₁ h₂ i₁ i₂ =>
    simp only [mul_assoc]
    exact i₁ (h₂.bounded.product hg) (i₂ hg h)
  | @limit r s b h₁ hb ht ih =>
    intro a
    obtain ⟨c,hc⟩ := hg.2
    have hs := (Modes.limit b h₁ hb ht).bounded
    refine spectral_limit hv (a:=fun n p => translationWave a p * (r n p * g p)) (b:=b*c)
      (fun n => (translationWave_bounded a).product ((h₁ n).bounded.product hg))
      ((translationWave_bounded a).product (hs.product hg)) ?_ ?_ (fun n => ih n hg h a)
    · intro n p
      rw [norm_mul,translationWave_norm,one_mul,norm_mul]
      exact mul_le_mul (hb n p) (hc p) (norm_nonneg _) ((norm_nonneg _).trans (hb n p))
    intro p
    exact ((ht p).mul_const (g p)).const_mul _

theorem Modes.test (hf : Modes f) (hv : Integrable (fun l => ‖v l‖^2) μ)
    (h : ∀ a, Read μ x v (S.U a y) (fun l => (T l).U a (v l))) :
    SpectralRead μ S T x y v f := by
  have he : TranslatedRead μ S T x y v (fun _ => 1) := by
    intro a
    simp only [mul_one]
    exact h a
  simpa only [translationWave_zero,mul_one,one_mul] using
    hf.against hv (Modes.const 1).bounded he 0

#print axioms XuGap.SelectedSector.TranslatedRead
#print axioms XuGap.SelectedSector.Modes.against
#print axioms XuGap.SelectedSector.Modes.test
end XuGap.SelectedSector
