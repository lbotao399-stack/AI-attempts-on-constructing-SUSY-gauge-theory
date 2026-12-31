import SliProj
import PtwoRead

/-!
# Use the raw Euclidean two-point integral on the support of each test
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SmoothProfiles

open Recon PointProfiles
variable {M : Mixture} {S : Schwinger} {G : Points} {o : Ops}
variable {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → M.T.U.smooth}
variable {w : Window} {m : ℕ} {r d : ℝ}


theorem support_right (f : Probe w) {U V : E4 → ℂ}
    (h : ∀ x ∈ tsupport f.f, U x = V x) :
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  (∫ x, f.f x * U x) = ∫ x, f.f x * V x := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  apply integral_congr_ae
  filter_upwards with x
  by_cases e : x ∈ tsupport f.f
  · rw [h x e]
  simp [image_eq_zero_of_nmem_tsupport e]

theorem support_left (f : Probe w) {U V : E4 → ℂ}
    (h : ∀ x ∈ tsupport f.f, U x = V x) :
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  (∫ x, conj (f.f x) * U x) = ∫ x, conj (f.f x) * V x := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  apply integral_congr_ae
  filter_upwards with x
  by_cases e : x ∈ tsupport f.f
  · rw [h x e]
  simp [image_eq_zero_of_nmem_tsupport e]

theorem atom_pair (b : Built S G o M) (hk : IsHeat κ) (a : PointField M.T κ A)
    (hr : 0 < r) (W V : Label) (f : Probe w) {x y : E4}
    (hx : x ∈ tsupport f.f) (hy : y ∈ tsupport f.f) :
    ⟪atom κ r w (M.read W) M.T.Ω x,atom κ r w (M.read V) M.T.Ω y⟫_ℂ =
      factor r * G 2 (joined (lone r x) (lone r y)) (pairLabels o W V) := by
  rw [atom,atom,inner_smul_left,inner_smul_right,← mul_assoc,← first_exact r f hx,
    ← first_exact r f hy,← each_pair b hk a hr]
  rfl

theorem gram_exact (b : Built S G o M) (hk : IsHeat κ) (a : PointField M.T κ A)
    {P : Fin m → Probe w} {g : Fin m → Test} (h : ∀ j, Lift κ (P j) (g j))
    (hr : 0 < r) (W V : Label) :
    SectorMoments.gram (whole M.T) (lifted g r) (M.read W) (M.read V) =
      duo G o P r W V := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  unfold SectorMoments.gram duo
  refine Finset.sum_congr rfl fun j _ => ?_
  change ⟪(M.T.field (M.read W) (PointProfiles.dilate r (g j)) M.T.Ω : M.T.H),
      (M.T.field (M.read V) (PointProfiles.dilate r (g j)) M.T.Ω : M.T.H)⟫_ℂ = _
  have t := fun U => field_average b.fields b.relativity.spectrum hk (h j) hr U b.fields.vacuum_trans
  rw [left_average (t (M.read W))]
  refine support_left (P j) (fun x hx => ?_)
  rw [t (M.read V) _]
  exact support_right (P j) (fun _ hy => atom_pair b hk a hr W V (P j) hx hy)

#print axioms SmoothProfiles.support_right
#print axioms SmoothProfiles.support_left
#print axioms SmoothProfiles.atom_pair
#print axioms SmoothProfiles.gram_exact
end SmoothProfiles
