import ActualFreeSmear432
import FreeGaussianSmooth
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! A literal finite free Gaussian word source for the exact
calibration labels. It binds the mixed free amplitudes to the same
profiles without assuming a numerical value for them. -/
namespace ChargeCalibration
open LatticeGap GoT MeasureTheory Set
open LinearJets.RadialGaussian
open scoped BigOperators ContDiff
noncomputable section

def freeWordPoint (w : CalibrationWord) (x : Fin w.length → E4) : ℂ :=
  pointRaw x (fun i => (w.get i).label)

theorem freeWordPoint_smooth (w : CalibrationWord) :
    ContDiffOn ℝ ∞ (freeWordPoint w) {x | Function.Injective x} := by
  classical
  unfold freeWordPoint pointRaw rawMoment
  apply ContDiffOn.sum
  intro v _
  apply contDiffOn_const.mul
  exact (wickWord_smooth v).comp
    ((contDiff_pi.mpr fun i => oldCoords_smooth.comp (contDiff_apply ℝ E4 i)).contDiffOn)
    (fun x hx i j e => hx (oldCoords_injective e))

def wordCompact (profiles : CalibrationProfile → Test) (w : CalibrationWord) :
    Set (Fin w.length → E4) := Set.pi univ (fun i => tsupport (profiles (w.get i).profile))

theorem wordCompact_isCompact (profiles : CalibrationProfile → Test)
    (hc : ∀ p, HasCompactSupport (profiles p)) (w : CalibrationWord) :
    IsCompact (wordCompact profiles w) :=
  isCompact_pi_infinite fun i => hc _

theorem wordCompact_disjoined (profiles : CalibrationProfile → Test) (w : CalibrationWord)
    (h : w.Pairwise (fun p s => Disjoint (tsupport (profiles p.profile))
      (tsupport (profiles s.profile)))) :
    wordCompact profiles w ⊆ {x | Function.Injective x} := by
  intro x hx
  intro i j he
  rcases lt_trichotomy i j with hij|rfl|hji
  · have hz := Set.disjoint_left.mp (h.rel_get_of_lt hij)
    exact False.elim (hz (hx i (mem_univ i)) (he.symm ▸ hx j (mem_univ j)))
  · rfl
  · have hz := Set.disjoint_left.mp (h.rel_get_of_lt hji)
    exact False.elim (hz (hx j (mem_univ j)) (he ▸ hx i (mem_univ i)))

def freeWordIntegrand (profiles : CalibrationProfile → Test) (w : CalibrationWord)
    (x : Fin w.length → E4) : ℂ :=
  (∏ i, profiles (w.get i).profile (x i)) * freeWordPoint w x

theorem freeWordIntegrand_support (profiles : CalibrationProfile → Test)
    (w : CalibrationWord) :
    Function.support (freeWordIntegrand profiles w) ⊆ wordCompact profiles w := by
  intro x hx i _
  by_contra hn
  have hzero : profiles (w.get i).profile (x i) = 0 := by
    by_contra hz
    exact hn (subset_closure hz)
  have hp : (∏ j, profiles (w.get j).profile (x j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hzero
  apply hx
  simp [freeWordIntegrand,hp]

theorem freeWord_integrable (profiles : CalibrationProfile → Test) (w : CalibrationWord)
    (hc : ∀ p, HasCompactSupport (profiles p))
    (hs : w.Pairwise (fun p s => Disjoint (tsupport (profiles p.profile))
      (tsupport (profiles s.profile)))) :
    Integrable (freeWordIntegrand profiles w) := by
  have hp : Continuous (fun x : Fin w.length → E4 =>
      ∏ i, profiles (w.get i).profile (x i)) :=
    continuous_finset_prod _ fun i _ => (profiles (w.get i).profile).continuous.comp (continuous_apply i)
  have hf : ContinuousOn (freeWordIntegrand profiles w) (wordCompact profiles w) :=
    hp.continuousOn.mul ((freeWordPoint_smooth w).continuousOn.mono (wordCompact_disjoined profiles w hs))
  exact (integrableOn_iff_integrable_of_support_subset (freeWordIntegrand_support profiles w)).mp
    (hf.integrableOn_compact (wordCompact_isCompact profiles hc w))

/-- Literal free reference word, including the normal Wick statistic
and actual compact derivative insertions in their original label order. -/
def freeWordRead (profiles : CalibrationProfile → Test) (w : CalibrationWord) : ℂ :=
  ∫ x : Fin w.length → E4, freeWordIntegrand profiles w x

structure ActualFreeCalibration where
  base : ActualCalibrationProfiles
  pair : ActualFreePair
  pair_g : pair.g = base.g
  pair_gp : pair.gp = base.gp
  compact : ∀ p, HasCompactSupport (base.read 1 p)
  separated : ∀ r (j : Fin (readTemplate r).n),
    ((readTemplate r).word j).Pairwise fun s t =>
      Disjoint (tsupport (base.read 1 s.profile)) (tsupport (base.read 1 t.profile))

def ActualFreeCalibration.readings (F : ActualFreeCalibration) : Readings :=
  rawReadings (freeWordRead (F.base.read 1))

/-- Mixed free values are the actual finite Gaussian integrals, not
free fit parameters. Only four exact original free identities remain:
divS=0, explicit divT, explicit scalar derivative Z, and SS=c0 Z. -/
def ActualFreeCalibration.reference (F : ActualFreeCalibration) : Free :=
  ChargeCalibration.reference F.pair.separation F.readings.ST F.readings.TS F.readings.TT

structure LiteralFreeFluxRows (F : ActualFreeCalibration) : Prop where
  S : F.readings.S = 0
  T : F.readings.T = F.reference.T
  Z : F.readings.Z = F.reference.Z
  SS : F.readings.SS = F.reference.lead

theorem freeValues_of_literal_rows (F : ActualFreeCalibration)
    (H : LiteralFreeFluxRows F) : F.readings = freeValues F.reference := by
  rcases H with ⟨hS,hT,hZ,hSS⟩
  cases hv : F.readings
  simp_all [freeValues,ActualFreeCalibration.reference,ChargeCalibration.reference]

end
end ChargeCalibration

#print axioms ChargeCalibration.freeWord_integrable
#print axioms ChargeCalibration.freeValues_of_literal_rows
