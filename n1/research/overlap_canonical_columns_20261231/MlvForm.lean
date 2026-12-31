import MlvClaim
import LvrEnd

/-!
# Extend a pair of basis labels at every strictly ordered smear without reconstruction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace MeanScaling

open SmoothProfiles LevelReadings VacuumTestsFree LocalVacuumTests
open SectorMoments (Width Counts)
open Function
variable {S : Schwinger} {G : Points} {o : Ops}
variable {n m : ℕ} {w : Window} {r : ℝ} {a : Levels n} {P : Fin m → Probe w}

theorem sesquilinear (pt : PointClauses S G o) {f : Fin 2 → Test}
    (k : TimeOrdered f) (L : Label.dim n →ₗ[ℂ] Label) (W V : Label.dim n) :
    S 2 (PointProfiles.pairLabels o (L W) (L V)) f =
    SectorMoments.form (SectorMoments.labels n)
      (fun i j => S 2 (PointProfiles.pairLabels o (L (SectorMoments.labels n i))
        (L (SectorMoments.labels n j))) f) W V := by
  let e := SectorMoments.labels n
  have h (Z : Label) : S 2 ![Z,L V] f = ∑ j, e.repr V j * S 2 ![Z,L (e j)] f := by
    have q := slot_apply pt ![Z,0] k 1 (L V)
    rw [up1] at q
    rw [← q]
    conv_lhs => rw [← e.sum_repr V]
    simp only [map_sum,map_smul,slot_apply,up1,smul_eq_mul]
  have q := slot_apply pt ![0,L V] k 0 (o.star (L W))
  rw [up0] at q
  unfold PointProfiles.pairLabels
  rw [← q]
  conv_lhs => rw [← e.sum_repr W]
  simp only [map_sum,map_smul,LinearMap.map_smulₛₗ,slot_apply,up0,smul_eq_mul]
  unfold SectorMoments.form
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h,Finset.mul_sum]

#print axioms MeanScaling.sesquilinear
end MeanScaling
