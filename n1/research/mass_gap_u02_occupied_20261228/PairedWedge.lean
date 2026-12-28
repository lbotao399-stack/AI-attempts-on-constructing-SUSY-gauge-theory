import XuGap.ParticleWord
import XuGap.PairedSpanning
import XuGap.PhysicalUnit

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The normalized physical wedge, including its phase

The determinant line is fixed by the ordered donor, including
fields where the overlap with the reference vanishes.
-/

variable {n : ℕ} [NeZero n] {P : Op n} {V : Ket (Slot n)} {l : List (Test (Slot n))}

theorem away_empty {u : Test (Slot n)} (h : Away u l) (t : EmptyState V) :
    destroy n (conjugated u) (particleWord l V) = 0 :=
  word_empty _ (t.vacuum _) (fun v hv => rowMetric_swap (h v hv))

theorem particle_unit (h : RowFrame P l) (t : EmptyState V) :
    fockForm (particleWord l V) (particleWord l V) = 1 := by
  induction h with
  | nil => exact t.norm
  | cons _ e a _ ih =>
    rw [particle_cons,give_isometry _ _ e (away_empty a t),ih]

theorem paired_donor (h : RowFrame P (pairedRows l)) (t : EmptyState V) :
    donor n (particleWord (pairedRows l) V) = 1 := by
  induction l with
  | nil => exact t.phase
  | cons u l ih =>
    rw [pairedRows] at h ⊢
    cases h with
    | cons _ e _ g =>
      cases g with
      | cons _ _ a tail =>
        change donor n (occupyPair u (particleWord (pairedRows l) V)) = 1
        rw [occupyPair_donor _ _ e (away_empty a t)]
        exact ih tail

theorem frame_independent (p : Quaternionic P) (h : PairedFrame P l)
    {k : List (Test (Slot n))} (q : PairedFrame P k) (t : EmptyState V) :
    particleWord (pairedRows l) V = particleWord (pairedRows k) V :=
  (paired_filled h t).unique (paired_filled q t) p
    ((paired_donor h.frame t).trans (paired_donor q.frame t).symm)

theorem wedge_reference (e : Even n) (h : PairedFrame (posChir n) l) (t : EmptyState V) :
    particleWord (pairedRows l) V = reference n :=
  (paired_filled h t).unique (reference_filled e) pos_quat
    ((paired_donor h.frame t).trans (donor_reference e).symm)

theorem wedge_original {U : Config n} {β : ℝ} (e : Even n) (ha : gaugeDensity β U ≠ 0)
    (h : PairedFrame (wilsonSpace U) l) (t : EmptyState V) :
    particleWord (pairedRows l) V = original U :=
  (paired_filled h t).unique (original_filled ha) (wilson_quat ha)
    ((paired_donor h.frame t).trans (donor_original e U).symm)

#print axioms XuGap.OriginalMeasure.Occupied.away_empty
#print axioms XuGap.OriginalMeasure.Occupied.particle_unit
#print axioms XuGap.OriginalMeasure.Occupied.paired_donor
#print axioms XuGap.OriginalMeasure.Occupied.frame_independent
#print axioms XuGap.OriginalMeasure.Occupied.wedge_reference
#print axioms XuGap.OriginalMeasure.Occupied.wedge_original

end XuGap.OriginalMeasure.Occupied
