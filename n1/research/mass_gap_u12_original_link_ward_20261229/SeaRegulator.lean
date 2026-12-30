import XuGap.ActualU1ResidualStageDec30
import XuGap.SeaNormalized
import XuGap.SeaExperiment

/-!
# Exact binding to the residual physical stage

Use the preexisting even torus, four antiperiodic seams, gauge
coefficient, spacing, source scaling and original denominator.
Only the sign of the residual parameter is strengthened.
-/

noncomputable section
open scoped Matrix
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.Measured.Window
namespace XuGap.Measured.Sea

variable (s : ActualU1ResidualStage) (h : 0 < s.rho)
    {I Ω : Type} [MeasurableSpace Ω]

def physical (D : History s.reference.geometry.n Ω)
    (r t f : I → Ω → s.reference.slots → ℂ)
    (b : I → I → Ω → ℂ) (fine : I → I → Bool) (w : I → I → Ω → ℝ → ℂ)
    (h : 0 < s.rho) : Experiment s.reference.geometry.n I Ω where
  D := D
  β := s.reference.beta
  m := s.mass
  even := s.reference.geometry.even
  pos := residual_mass_pos s h
  small := s.mass_le_one
  r := r
  t := t
  f := f
  b := b
  fine := fine
  w := w

theorem residual_hit (U : s.reference.gaugeConfig)
    (f r : I → Test s.reference.slots) (g : Test s.reference.slots) (i : I) :
    (fieldFrame _).hit (s.reference.physicalFieldRow ∘ f)
        (s.reference.physicalFieldRow ∘ r)
        (scaledDirection g s.reference.spacing) (s.eqRow U g) i =
      (s.reference.spacing:ℂ)^4 * physicalHit U s.mass f r g i :=
  scaled_hit U s.mass f r g s.reference.spacing s.reference.spacing_pos.le i

theorem residual_hit_word (U : s.reference.gaugeConfig)
    (ha : gaugeDensity s.reference.beta U ≠ 0)
    (f r : I → Test s.reference.slots) (b : I → I → ℂ)
    (g : Test s.reference.slots) (l : List I) (x : Bra s.reference.slots) :
    fieldKet U s.mass ((fieldFrame _).observe (s.reference.physicalFieldRow ∘ f)
      (s.reference.physicalFieldRow ∘ r) b
      ((fieldFrame _).equation (scaledDirection g s.reference.spacing) (s.eqRow U g) x) l) =
    mark (fun i => (s.reference.spacing:ℂ)^4 * physicalHit U s.mass f r g i)
      (fun k => fieldKet U s.mass ((fieldFrame _).observe (s.reference.physicalFieldRow ∘ f)
        (s.reference.physicalFieldRow ∘ r) b x k)) l := by
  have he (y : Bra s.reference.slots) :
      fieldKet U s.mass ((fieldFrame _).equation (scaledDirection g s.reference.spacing)
        (s.eqRow U g) y) = 0 := by
    rw [ActualU1ResidualStage.eqRow,← scaled_equation]
    exact sea_equation U ha s.mass _ y
  rw [Frame.observe_ward _ _ _ _ _ _ _ he,funext (residual_hit s U f r g)]

include h

theorem residual_measure :
    IsProbabilityMeasure (probability s.reference.geometry.n s.reference.beta s.mass) :=
  normalized _ _ s.reference.geometry.even (residual_mass_pos s h)

theorem residual_wick (k : ℕ)
    (f : s.reference.gaugeConfig → Fin k → s.reference.slots → ℂ) (hf : Continuous f) :
    Integrable (fun U => pairs (uncut U s.mass) (List.ofFn (f U)))
      (probability s.reference.geometry.n s.reference.beta s.mass) ∧
    (∫ U, pairs (uncut U s.mass) (List.ofFn (f U))
      ∂probability s.reference.geometry.n s.reference.beta s.mass) =
        (-1:ℂ)^(k*(k-1)/2) * s.read k f :=
  ⟨wick_integrable _ _ s.reference.geometry.even (residual_mass_pos s h) k f hf,
    wick_integral _ _ s.reference.geometry.even (residual_mass_pos s h) k f⟩

#print axioms XuGap.Measured.Sea.physical
#print axioms XuGap.Measured.Sea.residual_hit
#print axioms XuGap.Measured.Sea.residual_hit_word
#print axioms XuGap.Measured.Sea.residual_measure
#print axioms XuGap.Measured.Sea.residual_wick

end XuGap.Measured.Sea
