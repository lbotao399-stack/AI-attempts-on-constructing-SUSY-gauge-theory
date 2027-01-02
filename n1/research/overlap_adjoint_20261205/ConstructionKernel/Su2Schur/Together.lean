import Su2Schur.Whole

/-! One radius and one endpoint evaluation for the determinant and every retained coefficient. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Schur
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
open XuGap.Su2Construction.Network
open CliffordAlgebra
variable {n l : ℕ}


open XuGap.Su2Construction.Scalar

variable [NeZero n] {β m M : ℝ} {U : Config (n*3)} {d : Window}

theorem common_radius (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m)
    (hM : m ≤ M) (hd : Room d M) :
    Nonempty (Expansion d (logarithm U m)
      (Fintype.card (Slot (n*3)) * budget d M) (slotCost (d.rate/2) * budget d M)) ∧
    BothOrders d point point (fun u => covariance m (move U u)) (covarianceCost d.rate) ∧
    BothOrders d point Network.root (fun u => chartResponse m (move U u)) (responseCost d.rate) ∧
    BothOrders d Network.root Network.root (fun u => chartReduced m (move U u)) (reducedCost d.rate) :=
  ⟨logarithm_local h hm hM hd,all_kernels h hm hM hd⟩

theorem simultaneous (e : Even n) (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M)
    (t : Label (n*3) → ℝ) (ha : moveSU2 U t ∈ closure {V | gaugeDensity β V ≠ 0})
    (ht : Inside d.radius (fun a => (t a:ℂ))) (p : Bra (Slot n)) (q : Bra (Slot (n*3))) :
    fieldKet (moveSU2 U t) m (pull (mean (moveSU2 U t)) (1/3) p * q) =
      (vacuumFactor U m * Complex.exp (∑' k, homogeneous (logarithm U m) k (fun a => t a))) *
        ordered (0:Op n) (p * complexImage m (move U fun a => t a)
          (complex_skew h hm hM hd ht).2.2 q) := by
  have ht' : ∀ a, |t a| ≤ d.radius := fun a => by simpa using ht a
  have hs := (physical_power e h hm hM hd t ha d.radius_pos.le le_rfl ht').1.tsum_eq
  have hh : ∀ (Z : Links (n*3)) (hz : Z = actual (moveSU2 U t))
      (hk : (covariance m Z)ᵀ = -covariance m Z),
      complexImage m Z hk q = imagePolynomial ha m q := by
    intro Z hz hk
    subst Z
    exact image_actual ha m hk q
  rw [fine_integration e ha hm,hh _ (real_chart U t),hs]
  have he : vacuumLog U m + (vacuumLog (moveSU2 U t) m - vacuumLog U m) =
      vacuumLog (moveSU2 U t) m := by ring
  apply congrArg (· * ordered (0:Op n) (p * imagePolynomial ha m q))
  rw [vacuumFactor,vacuumFactor,← Complex.ofReal_exp,mul_assoc ((3:ℂ)⁻¹^_),
    mul_assoc (pf _),← Complex.ofReal_mul,← Real.exp_add,he]

end XuGap.Su2Construction.Schur
end
