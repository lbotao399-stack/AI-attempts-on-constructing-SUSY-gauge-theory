import ActualFirstRawMarkedRoster432
import ActualMarkedRawRoster

/-! Exact entire physical raw polynomial → original centered paired
first-list ket. Neither raw occurrence slots nor the -6 branch
are separately identified with centered X before this conversion.
Use actual donor changeForm and reverse order, retaining all needed
contact corrections. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix Complex CliffordAlgebra
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU2PairParticleHole XuGap.ActualU2LinearParticleHole
open XuGap.ActualU2FieldExteriorRepresentation XuGap.ActualU2ActualParticleHoleWick
open XuGap.ActualU2PairedTopRecursion XuGap.ActualU2QuaternionicBasis
open XuGap.ActualU2TopReferenceVacuum
open Step17Source.Occupied.Native Step17Source.Occupied.NativePair
open Step17Source.Occupied.Orientation Step17Source.Bilinear
open Step17Source.Occupied.HardTwo
variable (N : ℕ+)

/-- The literal actual all-degree centered first-list polynomial, with
the original pair index, true alternate form, original phase, and
reversed operator order; this map is linear on complete raw polynomials. -/
def originalCenteredFirstList (A : Paper.Grassmann N) : PFock (pairCount N.val) :=
  reverse (changeForm (contactB_zeroQuadratic (nativePlus N.val))
    (pairAlgebraMap N (phaseMap N A)))

theorem rawTarget_phase_all (U : Paper.GaugeField (N*2)) (A : Paper.Grassmann N) :
    Paper.berezin (Paper.gaussian (targetKernel N U)*A) =
      Paper.berezin (Paper.gaussian (originalKernel U)*phaseMap N A) := by
  have h:=berezin_phaseMap (Paper.gaussian (targetKernel N U)*A)
  rw [map_mul,phaseMap_gaussian,
    show -(targetKernel N U)=originalKernel U from (originalKernel_eq U).symm] at h
  exact h.symm

/-- Full physical bare read becomes the actual centered first-list
polynomial against the same filled paired occupied ket. This is the
all-degree version, so the upstream Wick path receiver must start
from this polynomial's actual ordered monomial roster. No pointwise
massless inverse and no independent fitted vacuum. -/
theorem actual_full_raw_to_centered_first (hEven : Even N.val)
    (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0)
    (L : Frame N) (hL : GoodPairs (antiunitary N) (occupiedRange N U) L)
    (A : Paper.Grassmann N) :
    Paper.berezin (Paper.gaussian (targetKernel N U)*A) =
      orientationSign N *
        pairedReferenceBra (nativePlus N.val)
          (pairedPlusEquiv (nativePlus N.val) (nativePlusEquiv N.val))
          (xExterior (nativePlus N.val) (originalCenteredFirstList N A)
            (pairWedge (pairedColumns N L))) := by
  rw [rawTarget_phase_all N U A]
  have he := LinearMap.congr_fun (full_raw_target_functional N hEven β hc U hw L hL)
    (phaseMap N A)
  change Paper.berezin (Paper.gaussian (originalKernel U)*phaseMap N A) =
    orientationSign N * pairedReferenceBra (nativePlus N.val) _
      (fieldExterior (nativePlus N.val) (reverse (pairAlgebraMap N (phaseMap N A)))
        (pairWedge (pairedColumns N L))) at he
  rw [he,actual_pair_wick_all_degrees]
  rfl

/-- Whole branch one source (including contact terms and their
relative signs), not each raw component naively read as X. -/
theorem actual_first_raw_marked_word_centering (hEven : Even N.val)
    (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0)
    (L : Frame N) (hL : GoodPairs (antiunitary N) (occupiedRange N U) L)
    (marks : List (RawPhysicalMark N)) :
    Paper.berezin (Paper.gaussian (targetKernel N U)*rawTermSum (wordTerms marks) U) =
      orientationSign N *
        pairedReferenceBra (nativePlus N.val)
          (pairedPlusEquiv (nativePlus N.val) (nativePlusEquiv N.val))
          (xExterior (nativePlus N.val)
            (originalCenteredFirstList N (rawPhysicalWord N marks U))
            (pairWedge (pairedColumns N L))) := by
  rw [wordTerms_eval]
  exact actual_full_raw_to_centered_first N hEven β hc U hw L hL _

#print axioms rawTarget_phase_all
#print axioms actual_full_raw_to_centered_first
#print axioms actual_first_raw_marked_word_centering
end Step17Source.Occupied.Marked
