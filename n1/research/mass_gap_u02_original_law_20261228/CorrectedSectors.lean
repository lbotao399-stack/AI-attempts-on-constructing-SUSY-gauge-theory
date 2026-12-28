import XuGap.ContactInversion
import XuGap.AxialTransport
import XuGap.MixedReadout

/-!
# The same zero-mode threshold, flags and denominator after contact subtraction

Triangularity is applied in the subspace of functions vanishing at
one configuration. This works for a singular field of any rank.
-/

noncomputable section
open Matrix MeasureTheory
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {k : ℕ} {r : ActualU1FiniteRegulator}

theorem originalJoint_support (r : ActualU1FiniteRegulator)
    (B F : r.gaugeConfig → Matrix (Fin k) r.slots ℂ) :
    Function.support (fun U => originalJoint r U (B U) (F U)) ⊆ activeBelow r k := by
  intro U h
  by_contra he
  let M : Submodule ℂ (r.gaugeConfig → ℂ) := LinearMap.ker (LinearMap.proj U)
  have hl : ∀ j ≤ k, ∀ D : Matrix (Fin j) r.slots ℂ, ∃ G, jointCoefficient r D G ∈ M := by
    intro j hj D
    refine ⟨0,?_⟩
    rw [originalJoint_bare]
    change originalProduct r U D = 0
    by_contra hx
    have ht := originalProduct_support r D (show U ∈ Function.support
      (fun V => originalProduct r V D) from hx)
    exact he ⟨ht.1,ht.2.trans hj⟩
  exact h (show originalJoint r U (B U) (F U) = 0 from
    jointCoefficient_from_choice M hl k le_rfl (B U) (F U))

theorem originalCorrected_detects (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (h : originalActive r U) (hk : actualU1Nullity r U = k) (B : Matrix (Fin k) r.slots ℂ) :
    originalCorrected r U B = originalProduct r U B := by
  match k with
  | 0 => exact originalCorrected_empty r U B
  | 1 =>
    have ht := actualU1Nullity_even r U h
    rw [hk] at ht
    exact False.elim (by obtain ⟨m,hm⟩ := ht; omega)
  | d+2 =>
    let M : Submodule ℂ (r.gaugeConfig → ℂ) := LinearMap.ker (LinearMap.proj U)
    have hl : ∀ j ≤ d, ∀ D : Matrix (Fin j) r.slots ℂ, (fun V => originalProduct r V D) ∈ M := by
      intro j hj D
      exact originalProduct_below r U D (by omega)
    exact sub_eq_zero.mp (show originalCorrected r U B - originalProduct r U B = 0 from
      original_corrected_difference M hl B)

def correctedRead (r : ActualU1FiniteRegulator)
    (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ) : ℂ :=
  (∫ U, originalCorrected r U (B U) ∂linkMeasure r.geometry.n) / actualU1VacuumDenominator r

theorem correctedRead_flagged {B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ}
    (hb : onOriginal r B) (F : FlagRule r.gaugeConfig) (d : ℕ) :
    correctedRead r B =
      (∑ j ∈ Finset.range (k+1), ∑ b : Fin d → Bool, ∫ U in originalSector r j,
        flagWeight F d b U • originalCorrected r U (B U) ∂linkMeasure r.geometry.n) /
        actualU1VacuumDenominator r := by
  have hi := originalCorrected_integrable hb
  rw [correctedRead,← integral_original_sectors hi (originalJoint_support r B B)]
  apply congrArg (fun z => z / actualU1VacuumDenominator r)
  exact Finset.sum_congr rfl fun _ _ =>
    (flagWeight_integral F d (hi.mono_measure Measure.restrict_le_self)).symm

theorem correctedRead_charge (r : ActualU1FiniteRegulator) (l : ℤ)
    (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ) (z : Fin k → ℂ)
    (hs : (∑ j, z j) = (l:ℂ)) (hz : ∀ U, originalActive r U → chiralRows (B U) z) :
    correctedRead r B = (∫ U in originalIndexSector r l,
      originalCorrected r U (B U) ∂linkMeasure r.geometry.n) / actualU1VacuumDenominator r := by
  classical
  rw [correctedRead,← integral_indicator (originalIndexSector_open r l).measurableSet]
  apply congrArg (fun w => w / actualU1VacuumDenominator r)
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro U
  by_cases hm : U ∈ originalIndexSector r l
  · rw [Set.indicator_of_mem hm]
  rw [Set.indicator_of_not_mem hm]
  change originalCorrected r U (B U) = 0
  by_contra h
  have ht := originalJoint_support r B B (show U ∈ Function.support
    (fun V => originalJoint r V (B V) (B V)) from h)
  have he := (originalCorrected_selection (hz U ht.1) h).symm.trans hs
  exact hm ⟨ht.1,by exact_mod_cast he⟩

end XuGap

#print axioms XuGap.originalJoint_support
#print axioms XuGap.originalCorrected_detects
#print axioms XuGap.correctedRead_flagged
#print axioms XuGap.correctedRead_charge
