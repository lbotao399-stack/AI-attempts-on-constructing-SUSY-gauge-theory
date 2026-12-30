import CartanBonds
import CartanThreshold
import CartanNullity

/-! Exact support and cochain pullback for periodic Cartan links. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

open MeasureTheory
variable {N : Side}

theorem magnetic_positive (β : ℝ) (N : Side) (l : Label) (α : Axis → ℝ)
    (hn : 20 ≤ N.val) :
    0 < gaugeDensity β (sheets (form l)) (magnetic N l α) :=
  witness_density_pos β _ _ (magnetic_witness N l α (cartan_small N hn))

theorem magnetic_supported (β : ℝ) (N : Side) (l : Label) (α : Axis → ℝ)
    (hn : 20 ≤ N.val) :
    magnetic N l α ∈ tsupport (gaugeDensity β (sheets (form l))) :=
  subset_closure (Function.mem_support.mpr (magnetic_positive β N l α hn).ne')

theorem magnetic_cap (N : Side) (l : Label) (α : Axis → ℝ) (hn : 20 ≤ N.val) :
    PlaqBound matter (magnetic N l α) (1/60) :=
  support_cap 0 _ (sheet_label N l).1 _ (magnetic_supported 0 N l α hn)

theorem magnetic_safe (N : Side) (l : Label) (α : Axis → ℝ) (hn : 20 ≤ N.val) :
    Safe (physicalFrame (magnetic N l α)).H ∧ Safe (rotated axes (magnetic N l α)).H ∧
    ∀ c, Safe (lineFrame (N:=N) (angle l α) c).H := by
  obtain ⟨_,p,q⟩ := support_safe 0 _ (sheet_label N l).1 _ (magnetic_supported 0 N l α hn)
  exact ⟨p,q,line_safe (angle l α) (magnetic_cap N l α hn)⟩

theorem magnetic_threshold (β : ℝ) (N : Side) (l : Label) (odd : fluxParity l = true)
    (α : Axis → ℝ) (n : ℕ) (even : N.val = 2*n) :
    (magnetic N l α ∈ tsupport (gaugeDensity β (sheets (form l))) ↔ 20 ≤ N.val) ∧
    (0 < gaugeDensity β (sheets (form l)) (magnetic N l α) ↔ 20 ≤ N.val) := by
  have imp : magnetic N l α ∈ tsupport (gaugeDensity β (sheets (form l))) → 20 ≤ N.val := by
    intro hs
    by_contra! bad
    exact outside_small β N (by omega) l odd α hs
  exact ⟨⟨imp,magnetic_supported β N l α⟩,⟨fun p =>
    imp (subset_closure (Function.mem_support.mpr p.ne')),magnetic_positive β N l α⟩⟩

def recentered (N : Side) (l : Label) (α : Axis → ℝ) (z : Signs N) :=
  flipLinks (magnetic N l α) z

theorem recentered_corrected (b : Faces N) (l : Label) (α : Axis → ℝ)
    (z : Signs N) (hz : changeFaces b z = sheets (form l)) (x : Site N) (i j : Axis) :
    corrected b (recentered N l α z) x i j =
      zrot (strength N * (fluxM l i j : ℝ)) := by
  have eq : b = changeFaces (sheets (form l)) z := by rw [← hz,change_twice]
  rw [eq,recentered,change_corrected,magnetic_corrected]

theorem recentered_witness (b : Faces N) (l : Label) (α : Axis → ℝ)
    (z : Signs N) (hz : changeFaces b z = sheets (form l)) (hn : 20 ≤ N.val) :
    recentered N l α z ∈ WitnessDomain b := by
  intro x i j _
  rw [recentered_corrected _ _ _ _ hz]
  exact zrot_witness _ ((face_angle_le _ _ _ _).trans_lt (cartan_small N hn))

theorem recentered_support (β : ℝ) (b : Faces N) (l : Label)
    (z : Signs N) (hz : changeFaces b z = sheets (form l)) (α : Axis → ℝ) :
    recentered N l α z ∈ tsupport (gaugeDensity β b) ↔
      magnetic N l α ∈ tsupport (gaugeDensity β (sheets (form l))) := by
  rw [show b = changeFaces (sheets (form l)) z by rw [← hz,change_twice],
    recentered,change_support]

theorem cartan_anchor (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l) (hn : 20 ≤ N.val) :
    ∃ z, changeFaces b z = sheets (form l) ∧
      ∀ α, 0 < gaugeDensity β b (recentered N l α z) ∧
        recentered N l α z ∈ tsupport (gaugeDensity β b) ∧
        PlaqBound matter (recentered N l α z) (1/60) ∧
        (∀ x i j, ‖1 - fund (corrected b (recentered N l α z) x i j)‖ ≤ strength N) ∧
        kernelDim (recentered N l α z) 0 =
          lineDim (N:=N) (angle l α) (0,0) + lineDim (N:=N) (angle l α) (0,1) := by
  obtain ⟨z,hz⟩ := to_sheet b l h
  refine ⟨z,hz,fun α => ?_⟩
  have s := (recentered_support β b l z hz α).mpr (magnetic_supported β N l α hn)
  have p := witness_density_pos β _ _ (recentered_witness b l α z hz hn)
  have cap := magnetic_cap N l α hn
  refine ⟨p,s,support_cap _ _ h.1 _ s,?_,?_⟩
  · intro x i j
    rw [recentered_corrected _ _ _ _ hz]
    exact (zrot_chord _).trans (face_angle_le _ _ _ _)
  rw [recentered,change_kernel _ cap z 0]
  exact cartan_nullity _ cap

theorem labelled_gauge_positive (β : ℝ) (b : Faces N) (l : Label)
    (h : Labelled b l) (hn : 20 ≤ N.val) :
    0 < ∫ U : Bkg N, gaugeDensity β b U ∂linkHaar N := by
  obtain ⟨z,hz⟩ := to_sheet b l h
  exact gauge_integral_pos β b _ (recentered_witness b l 0 z hz hn)

theorem cartan_source_pullback (β : ℝ) (b : Faces N) (l : Label)
    (z : Signs N) (hz : changeFaces b z = sheets (form l))
    (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (rows : List (Model N → ℂ)) (left : Bool) (d : ℕ)
    (size : 12*N.val^4 = 2*d + rows.length) (g : ℕ → ℂ)
    (f : Bkg N → ℂ) (hc : ContinuousOn f (tsupport (gaugeDensity β b))) :
    let p := portExpansion e rows left d
    let pullTest := fun test : Majorana1655.Expansion ℂ d → ℂ =>
      sameIntegral N (weighted β b (fun U => f U * test (p U)))
        (weighted β (sheets (form l)) (fun U => f (flipLinks U z) * test (p U)))
    pullTest (fun q => Majorana1655.saturation q g) ∧ pullTest (fun q => Majorana1655.mass q g) := by
  have back : b = changeFaces (sheets (form l)) z := by rw [← hz,change_twice]
  rw [back] at hc ⊢
  exact change_tests β _ (sheet_label N l).1 n even e z rows left d size g f hc

#print axioms magnetic_positive
#print axioms magnetic_supported
#print axioms magnetic_cap
#print axioms magnetic_safe
#print axioms magnetic_threshold
#print axioms recentered_corrected
#print axioms recentered_witness
#print axioms recentered_support
#print axioms cartan_anchor
#print axioms labelled_gauge_positive
#print axioms cartan_source_pullback
end Actual1655.EvenFlux
