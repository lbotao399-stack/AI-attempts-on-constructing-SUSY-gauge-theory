import Su2Quartic.Covariance

/-! Connected four-gluino vertex and full restoration in the physical ordered integral, including all null fibers. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Quartic
open XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open CliffordAlgebra
open XuGap.Su2Construction.Scalar
variable {n l : ℕ}


open ActualU1GaugeContinuityU01 ActualU2GaugeMass
variable [NeZero n] {β m : ℝ} {V : Config n}

theorem pairing_integral {A : Config (n*3) → Op n}
    (h : ∀ i j, Block.Bounded (n*3) (fun U => A U i j)) (i j k r : Slot n) :
    expectation β m V (fun U => pairing4 (A U) i j k r) =
      expectation β m V (fun U => A U i j * A U k r) -
      expectation β m V (fun U => A U i k * A U j r) +
      expectation β m V (fun U => A U i r * A U j k) := by
  unfold pairing4
  rw [expect_add (difference_bounded ((h i j).mul (h k r)) ((h i k).mul (h j r)))
    ((h i r).mul (h j k)),expect_sub ((h i j).mul (h k r)) ((h i k).mul (h j r))]

theorem connected_vertex (e : Even n) (hm : 0 ≤ m) (hp : 0 < partition β m V)
    (i j k r : Slot n) :
    reading n [i,j,k,r] (connected e hm β V) = vertex β m V i j k r := by
  have h (x y : Slot n) : Block.Bounded (n*3)
      (fun U => (responseMatrix β m U - quadratic β m V) x y) :=
    difference_bounded (entry_bounded β hm x y)
      (bounded_continuous (continuous_const (y:=quadratic β m V x y)))
  rw [centered_four,pairing_integral h,pair_center hm hp,pair_center hm hp,pair_center hm hp]
  rfl

theorem raw_split (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) (i j k r : Slot n) :
    reading n [i,j,k,r] (normalized e hm β V) =
      pairing4 (quadratic β m V) i j k r + vertex β m V i j k r := by
  rw [raw_four,pairing_integral (entry_bounded β hm),vertex,pairCov,pairCov,pairCov,pairing4]
  ring

theorem reconstruct (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) :
    polynomial e hm β V = (partition β m V:ℂ) •
      (Joint.weight (quadratic β m V) * connected e hm β V) := by
  rw [connected_restore,normalized]
  by_cases hz : partition β m V = 0
  · simp [absent e hm hz]
  exact (smul_inv_smul₀ (by exact_mod_cast hz : (partition β m V:ℂ) ≠ 0) _).symm

theorem physical_read (r : FixedRegulator) (hm : 0 ≤ m) (V : r.gaugeConfig)
    (p : Bra r.slots) :
    (imageVacuum r m).read V p = (partition r.beta m V:ℂ) *
      ordered (0:Op r.geometry.n)
        (p * (Joint.weight (quadratic r.beta m V) * connected r.geometry.even hm r.beta V)) := by
  rw [physical_image r hm,reconstruct,mul_smul_comm,map_smul,smul_eq_mul]

end XuGap.Su2Construction.Quartic
end
