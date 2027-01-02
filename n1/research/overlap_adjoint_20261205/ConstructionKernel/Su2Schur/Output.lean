import Su2Schur.Physical
import Su2Block.Physical

/-! The original averaged density on each Haar fiber, pairing the complete source polynomial with any polynomial in the retained variables. -/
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
open CliffordAlgebra
variable {n l : ℕ}


variable [NeZero n] {β m : ℝ} {U : Config (n*3)}

def monomials (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (m : ℝ) :=
  insertions (majoranaMatrix U m) (mean U) (physical_skew_closed h m)

def vacuumFactor (U : Config (n*3)) (m : ℝ) :=
  (3:ℂ)⁻¹^(6*n^4) * (Scalar.pf (lifted (1:Config (n*3)) m) *
    (Real.exp (Scalar.vacuumLog U m):ℂ))

def imagePolynomial (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (m : ℝ)
    (q : Bra (Slot (n*3))) : Bra (Slot n) :=
  monomials h m q * Joint.weight (reduced (majoranaMatrix U m) (mean U))

theorem fine_integration (e : Even n) (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m)
    (p : Bra (Slot n)) (q : Bra (Slot (n*3))) :
    fieldKet U m (pull (mean U) (1/3) p * q) =
      vacuumFactor U m * ordered (0:Op n) (p * imagePolynomial h m q) := by
  have he := full_source (majoranaMatrix U m) (mean U) (physical_skew_closed h m)
    e (physical_unit h hm).1 q p
  rw [precision_density _ (reduced_skew _ _ (physical_skew_closed h m)),mul_assoc p,
    factor,augmented_physical] at he
  rw [vacuumFactor,Scalar.reassemble e h hm]
  exact he

open Classical in
def gaugeImage (β m : ℝ) (U : Config (n*3)) (q : Bra (Slot (n*3))) :=
  if h : U ∈ closure {V | gaugeDensity β V ≠ 0} then
    ((gaugeDensity β U:ℂ) * vacuumFactor U m) • imagePolynomial h m q
  else 0

theorem pointwise_image (e : Even n) (hm : 0 ≤ m)
    (β : ℝ) (U : Config (n*3)) (p : Bra (Slot n)) (q : Bra (Slot (n*3))) :
    (gaugeDensity β U:ℂ) * fieldKet U m (pull (mean U) (1/3) p * q) =
      ordered (0:Op n) (p * gaugeImage β m U q) := by
  unfold gaugeImage
  split
  · rename_i h
    rw [fine_integration e h hm,mul_smul_comm,map_smul,smul_eq_mul,mul_assoc]
  rename_i h
  have hg : gaugeDensity β U = 0 := by
    by_contra hn
    exact h (subset_closure hn)
  rw [hg,Complex.ofReal_zero,zero_mul,mul_zero,map_zero]

theorem fiber_image (r : FixedRegulator) (hm : 0 ≤ m) (P : SourcePolynomial (fineRegulator r))
    {μ : ℝ} (hp : finiteTest (fineRegulator r) μ P) (V : r.gaugeConfig) (p : Bra r.slots) :
    (imageDensity r m P hp).read V p =
      ∫ w, ordered (0:Op r.geometry.n) (p * gaugeImage r.beta m (rebuild V w) (P (rebuild V w)))
        ∂fiberHaar r.geometry.n := by
  rw [image_read]
  simp only [positive_kernel,pointwise_image r.geometry.even hm]

theorem recover_word (e : Even n) (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m)
    {k : ℕ} (f : Fin k → Test (Slot (n*3))) :
    vacuumFactor U m * ordered (0:Op n) (imagePolynomial h m (blade f)) =
      fieldWord U m k f := by
  simpa only [pull_unit,one_mul,field_read] using (fine_integration e h hm 1 (blade f)).symm

end XuGap.Su2Construction.Schur
end
