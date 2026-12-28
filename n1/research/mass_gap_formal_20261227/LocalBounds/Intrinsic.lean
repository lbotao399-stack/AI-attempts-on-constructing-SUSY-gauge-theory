import LocalBounds.CanonicalTranslation
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Intrinsic vector measures and projections of a physical motion

The formulas select the unique finite vector measure with the given
Fourier transform and the unique operator with the corresponding
diagonal form. Existence on the physical sector is supplied by the
joint representation theorem. Neither selection depends on a chart.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral
open Continuum (Motion Generators Sector)

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

def Compose.translationLaw (m : Motion s) (v : H) (μ : Measure Four) : Prop :=
  IsFiniteMeasure μ ∧ ∀ x : Four, ⟪v,m.U (-merge x) v⟫_ℂ = ∫ p, phase x p ∂μ

def Compose.physicalMeasure (m : Motion s) (v : H) : Measure Four :=
  Classical.epsilon (translationLaw m v)

def Compose.physicalProj (m : Motion s) (K : Set Four) : Op H :=
  Classical.epsilon fun T : Op H => ∀ v, ⟪T v,v⟫_ℂ = ((physicalMeasure m v).real K : ℂ)

theorem Compose.law_unique {v : H} {μ ν : Measure Four}
    (h : translationLaw m v μ) (k : translationLaw m v ν) : μ = ν := by
  letI : IsFiniteMeasure μ := h.1
  letI : IsFiniteMeasure ν := k.1
  have sep (p : Four) (hp : p ≠ 0) : Spectral.pair p ≠ 0 := by
    intro eq
    apply hp
    apply freq_injective
    apply LinearMap.ext
    intro x
    change Spectral.pair p (Spectral.split x) = Spectral.pair 0 (Spectral.split x)
    rw [eq,map_zero]
  have cont : Continuous (fun t : Four × Four => Spectral.pair t.1 t.2) :=
    (continuous_fst.fst.mul continuous_snd.fst).add (continuous_snd.snd.inner continuous_fst.snd)
  exact ext_of_integral_char_eq Real.continuous_probChar Real.probChar_ne_one sep cont
    (fun x => (h.2 x).symm.trans (k.2 x))

variable {X : Type*} [MeasurableSpace X] {η : Measure X} {S : Model H η}

theorem Compose.model_law (action : ∀ x, m.U x = S.U (-x)) (v : H) :
    translationLaw m v (S.μ v) := by
  refine ⟨inferInstance,fun x => ?_⟩
  rw [action,neg_neg,Model.U,split_four,S.characteristic]

theorem Compose.physical_measure (action : ∀ x, m.U x = S.U (-x)) :
    physicalMeasure m = S.μ := by
  funext v
  have h := model_law action v
  exact law_unique (Classical.epsilon_spec ⟨S.μ v,h⟩) h

theorem Compose.physical_projection (action : ∀ x, m.U x = S.U (-x))
    {K : Set Four} (hK : MeasurableSet K) : physicalProj m K = S.proj K := by
  let law (T : Op H) := ∀ v, ⟪T v,v⟫_ℂ = ((physicalMeasure m v).real K : ℂ)
  have h : law (S.proj K) := by
    intro v
    rw [physical_measure action,← S.mass_real v hK,Complex.ofReal_pow,S.hermitian hK]
    have eq := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (S.proj K v)
    rw [S.hermitian hK,S.nested hK hK (Subset.refl _)] at eq
    exact eq
  have g : law (physicalProj m K) := Classical.epsilon_spec (show ∃ T, law T from ⟨_,h⟩)
  have e := (ext_inner_map (physicalProj m K).toLinearMap (S.proj K).toLinearMap).mp
    (fun v => (g v).trans (h v).symm)
  exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun e v

#print axioms XuGap.Compose.law_unique
#print axioms XuGap.Compose.model_law
#print axioms XuGap.Compose.physical_measure
#print axioms XuGap.Compose.physical_projection
end XuGap
