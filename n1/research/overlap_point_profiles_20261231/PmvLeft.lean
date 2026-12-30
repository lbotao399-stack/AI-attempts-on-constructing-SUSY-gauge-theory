import PmvOne
import Recon.Proof.PointPairingHeat
import HspShift

/-!
# Adjoints and heat transfer on an invariant bra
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

theorem fixed_mean (hk : IsHeat κ) {t : ℝ} (ht : 0 < t)
    {u : T.H} (p : Fixed T u) : Band.smear T.U (κ t) u = u := by
  have m := SectorMoments.heat_mass hk ht
  unfold SectorMoments.UnitMass at m
  rw [Band.smear_apply]
  unfold MixedVacuum.Fixed at p
  simp only [p,integral_smul_const,m,one_smul]

theorem left_adjoint (b : Core T) (W : T.L) (h : Test) (u v : T.U.smooth) :
    ⟪(u : T.H),(T.field (T.star W) h v : T.H)⟫_ℂ =
      ⟪(T.field W (GoT.Deriv.cj h) u : T.H),(v : T.H)⟫_ℂ := by
  have e := b.laws.field_star W (GoT.Deriv.cj h) h
    (by intro x; rw [GoT.Deriv.cj_apply,starRingEnd_self_apply]) u v
  simpa only [inner_conj_symm] using congrArg conj e.symm

theorem conjugate_integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (e : ∀ x, conj (f x) = g x) :
    conj (∫ x, f x ∂μ) = ∫ x, g x ∂μ :=
  integral_conj.symm.trans (integral_congr_ae (Eventually.of_forall e))

theorem smear_bra (h : Test) (v w : T.H) :
    letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
    ⟪Band.smear T.U (GoT.Deriv.cj h) v,w⟫_ℂ =
      ∫ x, h x * ⟪T.U.trans x v,w⟫_ℂ := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  rw [← inner_conj_symm,Band.smear_apply,← integral_inner (T.U.smear_integrable _ v)]
  refine @conjugate_integral E4 _ _ _ _ (fun x => ?_)
  simp only [inner_smul_right,map_mul,GoT.Deriv.cj_apply,starRingEnd_self_apply,
    inner_conj_symm]

theorem point_add (s t : ℝ) (y : E4) : point (s+t) y = upAll s (point t y) := by
  funext j μ
  simp only [upAll,point,Recon.up]
  split <;> push_cast <;> ring

theorem heat_point (b : Core T) (hk : IsHeat κ) (a : PointField T κ A)
    (V : T.L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (y : E4) :
    Band.smear T.U (κ s) (A 1 (fun _ => V) (point t y)) =
      (A 1 (fun _ => V) (point (s+t) y) : T.H) := by
  rw [point_add]
  exact Recon.Pairing.heatPoints b hk a _ (point_mem ht y) hs

#print axioms PointProfiles.fixed_mean
#print axioms PointProfiles.left_adjoint
#print axioms PointProfiles.conjugate_integral
#print axioms PointProfiles.smear_bra
#print axioms PointProfiles.point_add
#print axioms PointProfiles.heat_point
end PointProfiles
