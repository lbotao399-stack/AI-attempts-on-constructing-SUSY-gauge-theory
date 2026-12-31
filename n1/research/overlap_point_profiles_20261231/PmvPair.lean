import PmvLeft

/-!
# A two-point vector tested against any invariant vector reproduces the split field pairing
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace PointProfiles

open Recon
variable {T : Theory} {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth}

theorem integrate_pair (b : Core T) (hk : IsHeat κ) (a : PointField T κ A)
    (W V : T.L) {d s t : ℝ} (hd : 0 < d) (hs : 0 < s) (ht : 0 < t) (y : E4)
    {u : T.U.smooth} (p : Fixed T u) (h : Test) (ch : HasCompactSupport h) :
    letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
    (∫ x, h x * ⟪(u : T.H),(A 2 ![T.star W,V] (pair d (s+t) x y) : T.H)⟫_ℂ) =
    ∫ x, h x * ⟪T.U.trans x (T.field W (κ s) u),(A 1 (fun _ => V) (point t y) : T.H)⟫_ℂ := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  let z := point (s+t) y
  have hz := point_mem (add_pos hs ht) y
  have sy := (heat_laws T.U b.spectrum κ hk).2
  unfold pair
  rw [a.step 1 ![T.star W,V] h ch d hd z hz,← sy d hd,Recon.heat,fixed_mean hk hd p]
  have e : (fun j : Fin 1 => ![T.star W,V] j.succ) = (fun _ => V) := by
    funext j
    fin_cases j
    rfl
  rw [e]
  change ⟪(u : T.H),(T.field (T.star W) h (A 1 (fun _ => V) (point (s+t) y)) : T.H)⟫_ℂ = _
  rw [left_adjoint b,← heat_point b hk a V hs ht y,← sy s hs,Recon.heat,
    exchange b.laws W p,smear_bra]

theorem split_pair : PairClaim := by
  intro T κ A b hk a W V d s t hd hs ht x y u p
  rw [← single b hk a V ht y,← translate b.laws W p]
  have c := step_cont a ![T.star W,V] (point_mem (add_pos hs ht) y) hd
  exact congrFun (Near.eq_of_tests (continuous_const.inner (𝕜 := ℂ) c)
    ((T.U.trans_continuous _).inner (𝕜 := ℂ) continuous_const)
    (integrate_pair b hk a W V hd hs ht y p)) x

#print axioms PointProfiles.integrate_pair
#print axioms PointProfiles.split_pair
end PointProfiles
