import XuGap.WardContactBorder
import XuGap.WardContactEstimate
import XuGap.WardGramPhysical

/-!
# The row price of all native contacts

This estimate includes simultaneous coincidences. At the physical
spacing the residual mass contributes a gain on the entire unit interval.
-/

noncomputable section
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.WardGram
open XuGap.ActualFilledCenteredNative948 XuGap.ActualFilledCenteredSeparated948
namespace XuGap.WardContact

variable {n k : ℕ} [NeZero n] (β : ℝ) (U : Config n) (m : ℝ)
    {t : ℝ} {p : ℕ}

theorem centered_soft (f : Fin k → NativeRow n)
    (e : Even n) (hu : gaugeDensity β U ≠ 0) (hm : 0 ≤ m) (ht : 0 < t) (hp : 0 < p) :
    ‖LatticeGap.berezin U m (centered (List.ofFn f))‖ ≤
      pressure (kernel U m) p t * ∏ i, (Real.sqrt (|1-m| * t⁻¹) * len (f i)) :=
  modified_soft β U m f hu ht hp (centered_border β U m f e hu hm)

theorem separated_soft (ws : List (List (NativeRow n))) (h : ws.Pairwise siteSeparated)
    (e : Even n) (hu : gaugeDensity β U ≠ 0) (hm : 0 ≤ m) (ht : 0 < t) (hp : 0 < p) :
    ‖LatticeGap.berezin U m (ws.map centered).prod‖ ≤
      pressure (kernel U m) p t *
        ∏ i, (Real.sqrt (|1-m| * t⁻¹) * len (ws.flatten.get i)) := by
  rw [← centered_flatten_siteSeparated ws h]
  have hh := centered_soft β U m ws.flatten.get e hu hm ht hp
  rwa [List.ofFn_get] at hh

theorem centered_physical (f : Fin k → NativeRow n)
    (e : Even n) (hu : gaugeDensity β U ≠ 0) (hm : 0 ≤ m) (ht : 0 < t) (hp : 0 < p) :
    ‖LatticeGap.berezin U m (centered (List.ofFn fun i => smearedGluinoRow t (f i)))‖ ≤
      pressure (kernel U m) p t * ∏ i, (Real.sqrt |1-m| * physicalLen t (f i)) := by
  have h := centered_soft β U m (fun i => smearedGluinoRow t (f i)) e hu hm ht hp
  simpa only [Real.sqrt_mul (abs_nonneg _),mul_assoc,spacing ht] using h

#print axioms XuGap.WardContact.centered_soft
#print axioms XuGap.WardContact.separated_soft
#print axioms XuGap.WardContact.centered_physical

end XuGap.WardContact
