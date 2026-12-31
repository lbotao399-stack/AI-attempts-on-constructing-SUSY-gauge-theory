import PstClaim
import PmvTest

/-!
# Zero integral and the correct normalization of the lifted tests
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
variable {T : Theory} {κ : ℝ → Test} {r d : ℝ} {m p : ℕ}

def profile (κ : ℝ → Test) (P : Probes m p) (j : Fin m) : Test :=
  ∑ i, P.coeff j i • shift (P.site j i).x (κ (P.site j i).t)

def liftTest (κ : ℝ → Test) (P : Probes m p) (r : ℝ) (j : Fin m) : Test :=
  ∑ i, P.coeff j i • sample κ r (P.site j i).t (P.site j i).x

theorem lift_scale (κ : ℝ → Test) (P : Probes m p) (hr : 0 < r) (j : Fin m) (x : E4) :
    liftTest κ P r j (r • x) = profile κ P j x := by
  simp only [liftTest,profile,GoT.sum_apply,GoT.smul_apply,sample_scale _ hr]

theorem lift_integral (hk : IsHeat κ) (P : Probes m p) (hr : 0 < r) (j : Fin m) :
    letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
    (∫ y, liftTest κ P r j y) = 0 := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  simp only [liftTest,GoT.sum_apply,GoT.smul_apply,smul_eq_mul]
  rw [integral_finset_sum _ (fun i _ =>
    ((sample κ r (P.site j i).t (P.site j i).x).integrable).const_mul _)]
  simp only [integral_const_mul,sample_mass hk hr (Site.pos _),← Finset.sum_mul,P.zero,zero_mul]

theorem lift_field (b : Core T) (hk : IsHeat κ) (P : Probes m p) (hr : 0 < r)
    (j : Fin m) (V : T.L) {u : T.U.smooth} (hu : Fixed T u) :
    (T.field V (liftTest κ P r j) u : T.H) =
      ∑ i, coefficient r P j i • (T.field V
        (shift (r • (P.site j i).x) (κ (r * (P.site j i).t))) u : T.H) := by
  simp only [liftTest,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_sum,Submodule.coe_smul_of_tower,sample_field b hk V hu hr (Site.pos _),
    smul_smul,coefficient,fourth]

#print axioms PointProfiles.profile
#print axioms PointProfiles.liftTest
#print axioms PointProfiles.lift_scale
#print axioms PointProfiles.lift_integral
#print axioms PointProfiles.lift_field
end PointProfiles
