import ExactContacts.StripFactors

/-!
# The magnetic seam cancels on the retained open strips
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open MeasureTheory XuGap.MagneticGrid Marked
variable {R β : ℝ} {u : SU2}
open LatticeMove (plaq)
open XuGap.ActualU1WilsonFrameU01 (advancePerm)
attribute [local instance] linkProb
variable {n : ℕ} [NeZero n] {l j : Link n} {s : Finset (Link n)}
open LatticeGap

theorem strip_plaquette (A : Config n) (x : Site n) (h : x.1.val+1 < n) (j : Fin 4) :
    (coverSquare A x 0 j : Mat2) = fundamental (plaq (seam A) x 0 j) := by
  by_cases e : 0 = j
  · subst j
    have u : coverSquare A x 0 0 = 1 := by
      unfold coverSquare
      dsimp only
      group
    have v : plaq (seam A) x 0 0 = 1 := by unfold plaq; group
    rw [u,v]
    rfl
  have b : (coord x 0).val+1 ≠ n := h.ne
  have k : wind x 0 = 0 := if_neg b
  rw [←LatticeMove.plaquette_eq,plaquette_conversion _ _ _ _ e,k]
  simp [crossing]

theorem magnetic_majorant (d : 0 ≤ β) (e : R^2 = β+1) (A : Config n) :
    Magnetic.gaugeDensity β A ≤
      (Real.exp β * Real.exp 2)^(6*n^4) * timeProduct (strips n) R (seam A) := by
  rw [←gauge_eq]
  apply strip_majorant (seam A) R (fun x i j => plaquetteWeight β (coverSquare A x i j))
  · exact fun _ _ _ => mul_nonneg (Real.exp_pos _).le (collar_nonnegative _)
  · exact fun x i j => face_plain d (XuGap.MagneticGrid.special _ (cover_special A x i j))
  intro x h j
  rw [strip_plaquette A x h]
  exact face_envelope e _

theorem strip_integral (n : ℕ) [NeZero n] (R : ℝ) :
    (∫ A, timeProduct (strips n) R (seam A) ∂linkMeasure n) =
      faceAverage R ^ (3*(n-1)*n^3) := by
  have h := (shift_preserving n).integral_comp' (timeProduct (strips n) R)
  simp only [shift_eq] at h
  rw [h,time_average R (Finset.Subset.refl _),strip_count]

end ExactContacts.Radial
