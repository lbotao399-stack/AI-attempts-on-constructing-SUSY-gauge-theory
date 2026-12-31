import ChargeLimit.ScalarMomentum
import ChargeLimit.StepAlgebra
import ChargeLimit.ClosedMomenta

/-! Reading joint characters as a continuous map to the compactified
momentum cone. A spatial slice at time one detects the entire map. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Flow E} {s t : ℝ}
variable {J : ℝ → Three → EndOp E}

namespace Equations
variable (h : Equations J) (hD : Difference J)
include hD

lemma sample (φ : h.Character) : ScalarStep.Sample (fun t a => φ (h.step t a)) where
  join s t hs ht a b := by rw [h.step_mul hs ht,map_mul]
  star_eq t ht a := by rw [← h.step_star ht,map_star]
  norm t ht a := (NonUnitalStarAlgHom.norm_apply_le φ _).trans (h.step_bound ht a)
  diff t ht a ha := h.step_difference hD φ ht a ha

lemma physical (φ : h.Character) : ∃ q : CompactMomenta, ∀ t, 0 < t → ∀ a,
    spectrumValue (heatSymbol (tick t + locate a)) q = φ (h.step t a) := by
  rcases ScalarStep.classify (h.sample hD φ) with hz|⟨p,hp,hp'⟩
  · exact ⟨OnePoint.infty,fun t ht a => (hz t ht a).symm⟩
  exact ⟨(⟨p,hp⟩ : Momenta),fun t ht a => (phase_eq _ _ _).trans (hp' t ht a).symm⟩

def read (h : Equations J) (hD : Difference J) (φ : h.Character) : CompactMomenta :=
  (h.physical hD φ).choose

lemma reads (φ : h.Character) (ht : 0 < t) (a : Three) :
    spectrumValue (heatSymbol (tick t + locate a)) (h.read hD φ) = φ (h.step t a) :=
  (h.physical hD φ).choose_spec t ht a

theorem continuous_read : Continuous (h.read hD) := by
  refine observations_embedding.continuous_iff.mpr (continuous_pi fun a => ?_)
  exact ((gelfandTransform ℂ h.algebra (h.step 1 a)).continuous).congr
    fun φ => (h.reads hD φ one_pos a).symm

def spectrum (h : Equations J) (hD : Difference J) : C(h.Character,CompactMomenta) :=
  ⟨h.read hD,h.continuous_read hD⟩

end Equations
end ChargeLimit.Heat
