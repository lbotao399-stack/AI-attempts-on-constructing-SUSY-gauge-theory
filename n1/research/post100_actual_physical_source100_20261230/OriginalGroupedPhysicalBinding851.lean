import OriginalGroupedPairedSource851
import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Literal original U01 regulator binding of the grouped paired-source
index estimate. Centered covariance is Source (3), not an inverse at
zero mass, and the original Pfaffian, gauge collar, Haar and denominator
are retained. Positivity, true asymmetric marked-probe bound and the
grouped quaternionic/Hölder estimate are explicit upstream premises. -/
noncomputable section
open scoped BigOperators Matrix
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
namespace Overlap.SeaMass.GroupedCharge

variable {n : ℕ} [NeZero n]

/-- Literal chiral zero-mode count from original ChiralModes/OverlapIndex. -/
def plusZeroModes (U : Config n) :=
  LinearMap.ker (overlap U).mulVecLin ⊓
    LinearMap.ker (1 - chir (n := n)).mulVecLin

def minusZeroModes (U : Config n) :=
  LinearMap.ker (overlap U).mulVecLin ⊓
    LinearMap.ker (1 + chir (n := n)).mulVecLin

def originalIndex (U : Config n) : ℤ :=
  (Module.finrank ℂ (plusZeroModes U):ℤ) -
    (Module.finrank ℂ (minusZeroModes U):ℤ)

def originalHalfIndex (U : Config n) : ℤ := originalIndex U / 2

theorem half_index_twice (U : Config n) (h : Even (originalIndex U)) :
    2 * originalHalfIndex U = originalIndex U := by
  obtain ⟨z,hz⟩ := h
  unfold originalHalfIndex
  omega

/-- Source (3): the unscaled centered covariance on the actual positive sea. -/
def originalCenteredCov (U : Config n) (m : ℝ) : Op n :=
  (1 - overlap U) * (massive U m)⁻¹ * (charge (n := n))⁻¹

/-- Source (2): pair f with its literal conjugate spin-J partner. -/
def originalPairedRows {k : ℕ} (f : Fin k → Slot n → ℂ) :
    Fin (2*k) → Slot n → ℂ := fun i j =>
  let l : Fin k := ⟨i.val/2, by have := i.isLt; omega⟩
  if i.val % 2 = 0 then f l j
  else ∑ h : Slot n, star (f l h) * (liftSpin spinJ : Op n) h j

/-- Complete Pfaffian coefficient, with the original Pf appearing ONCE.
The original complete-pair orientation is σ^k; σ is the Weyl sign. -/
def originalPairedDensity {k : ℕ} (β m σ : ℝ)
    (f : Config n → Fin k → Slot n → ℂ) (U : Config n) : ℝ :=
  let F := originalPairedRows (f U)
  let A : Matrix (Fin (2*k)) (Fin (2*k)) ℂ :=
    fun i j => ∑ h : Slot n, ∑ l : Slot n,
      F i h * originalCenteredCov U m h l * F j l
  gaugeDensity β U *
    (((σ:ℂ)^k) * vacuum U m * pfaffianOrdered (2*k) A).re

theorem paired_empty (β m σ : ℝ)
    (f : Config n → Fin 0 → Slot n → ℂ) (U : Config n) :
    originalPairedDensity β m σ f U = gaugeDensity β U * (vacuum U m).re := by
  simp [originalPairedDensity, pfaffianOrdered, orderedWord]

def pairedWeylSign (j : Fin 4) : ℝ := if j=0 ∨ j=2 then 1 else -1

structure OriginalPairedRoster (n : ℕ) where
  count : Fin 4 → ℕ
  rows : (j : Fin 4) → Config n → Fin (count j) → Slot n → ℂ

def rosterDensity (R : OriginalPairedRoster n) (β m : ℝ)
    (j : Fin 4) (U : Config n) : ℝ :=
  originalPairedDensity β m (pairedWeylSign j) (R.rows j) U

def rosterCharge (R : OriginalPairedRoster n) : Fin 4 → ℝ :=
  pairedCharge (R.count 0:ℝ) (R.count 1:ℝ) (R.count 2:ℝ) (R.count 3:ℝ)

omit [NeZero n] in
theorem roster_charge_eq (R : OriginalPairedRoster n) (j : Fin 4) :
    rosterCharge R j = pairedWeylSign j * (R.count j:ℝ) := by
  fin_cases j <;> simp [rosterCharge,pairedCharge,pairedWeylSign]

/-- The actual original normalized full grouped coefficient's sector
contribution is integrated against the same link measure and denominator.
The grouped density G includes the one original gauge density and p_m.
Its literal grouped-Pfaffian/Hölder bound is an upstream premise. -/
theorem literal_original_grouped_bound
    (R : OriginalPairedRoster n) (β m r t K : ℝ)
    (S : Finset ℤ) (G : Config n → ℝ) (C : Fin 4 → ℝ)
    (hr : (R.count 0:ℝ)+(R.count 1:ℝ)+(R.count 2:ℝ)+(R.count 3:ℝ)=2*r)
    (ht : 1 ≤ t) (hK : 0 ≤ K)
    (hZ : 0 < (denominator (n:=n) β m).re)
    (hC : ∀ j, 0 ≤ C j)
    (hP : ∀ j U, 0 ≤ rosterDensity R β m j U)
    (hI : ∀ j q, Integrable (fun U => if originalHalfIndex U=q
      then rosterDensity R β m j U else 0) (linkMeasure n))
    (hpI : ∀ j, Integrable (fun U => rosterDensity R β m j U *
      Real.exp (t*((originalHalfIndex U:ℝ)-rosterCharge R j))) (linkMeasure n))
    (hnI : ∀ j, Integrable (fun U => rosterDensity R β m j U *
      Real.exp ((-t)*((originalHalfIndex U:ℝ)-rosterCharge R j))) (linkMeasure n))
    (hp : ∀ j, signedSource (linkMeasure n) originalHalfIndex
      (rosterDensity R β m j) (denominator (n:=n) β m).re (rosterCharge R j) t ≤ C j)
    (hn : ∀ j, signedSource (linkMeasure n) originalHalfIndex
      (rosterDensity R β m j) (denominator (n:=n) β m).re (rosterCharge R j) (-t) ≤ C j)
    (hHolder : ∀ q ∈ S, sectorSource (linkMeasure n) originalHalfIndex G
      (denominator (n:=n) β m).re q ≤ K*Real.exp (t*r/2) *
      root4 (sectorSource (linkMeasure n) originalHalfIndex (rosterDensity R β m 0)
          (denominator (n:=n) β m).re q *
        sectorSource (linkMeasure n) originalHalfIndex (rosterDensity R β m 1)
          (denominator (n:=n) β m).re q *
        sectorSource (linkMeasure n) originalHalfIndex (rosterDensity R β m 2)
          (denominator (n:=n) β m).re q *
        sectorSource (linkMeasure n) originalHalfIndex (rosterDensity R β m 3)
          (denominator (n:=n) β m).re q)) :
    (∑ q ∈ S, sectorSource (linkMeasure n) originalHalfIndex G
      (denominator (n:=n) β m).re q) ≤
      K * root4 (C 0*C 1*C 2*C 3) *
        (Real.exp r * ∑' q : ℤ, Real.exp (-|(q:ℝ)|)) := by
  exact grouped_actual_four_sector_sources (linkMeasure n) originalHalfIndex
    (rosterDensity R β m) (denominator (n:=n) β m).re S
    (sectorSource (linkMeasure n) originalHalfIndex G (denominator (n:=n) β m).re)
    C (R.count 0:ℝ) (R.count 1:ℝ) (R.count 2:ℝ) (R.count 3:ℝ)
    r t K (by positivity) (by positivity) (by positivity) (by positivity)
    hr ht hK hZ hC hP hI hpI hnI hp hn hHolder

#print axioms Overlap.SeaMass.GroupedCharge.originalIndex
#print axioms Overlap.SeaMass.GroupedCharge.half_index_twice
#print axioms Overlap.SeaMass.GroupedCharge.originalCenteredCov
#print axioms Overlap.SeaMass.GroupedCharge.originalPairedRows
#print axioms Overlap.SeaMass.GroupedCharge.originalPairedDensity
#print axioms Overlap.SeaMass.GroupedCharge.paired_empty
#print axioms Overlap.SeaMass.GroupedCharge.roster_charge_eq
#print axioms Overlap.SeaMass.GroupedCharge.literal_original_grouped_bound

end Overlap.SeaMass.GroupedCharge
