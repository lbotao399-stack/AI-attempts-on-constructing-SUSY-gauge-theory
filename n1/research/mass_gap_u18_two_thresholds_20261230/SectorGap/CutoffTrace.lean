import SectorGap.FiniteTrace
import SectorGap.ScalarTrace

/-!
# Trace comparison at one cutoff

Use just one scalar stress polynomial and the contrast of the two
remaining words. The common scalar cancels. Separate diagonal or
ensemble estimates give this test, with a factor three.
-/

noncomputable section
open LatticeGap LatticeDag.Energy ChargeCalibration
namespace SectorGap.FiniteCell

variable {f : CouplingFamily} {x a q ε : ℝ} {i N : ℕ} {Q : Scalar}

def Trace (f : CouplingFamily) (x : ℝ) (i N : ℕ) (Q : Scalar) (a q ε : ℝ) : Prop :=
  Errors a slopeFactor (rat (f.tr x) i N) ((f.tr x).side i ^ 4)
    (stressDifference (f.tr x) i N Q) (contrast f x i N (standard Q)) q ε

theorem Trace.of_parts (t : Stencil)
    (ct : ∀ μ, |a * stressDifference (f.tr x) i N (t.T μ μ) -
        rat (f.tr x) i N * (f.tr x).side i ^ 4 * q| ≤
        rat (f.tr x) i N * (f.tr x).side i ^ 4 * ε)
    (scale : |a * (t.x + slopeFactor) * stressDifference (f.tr x) i N (total t)| ≤
      slopeFactor * (4*rat (f.tr x) i N*(f.tr x).side i ^ 4) * ε)
    (plain : |a*rat (f.tr x) i N*(measurements f x i N t).errA| ≤
      slopeFactor * (4*rat (f.tr x) i N*(f.tr x).side i ^ 4) * ε)
    (magnetic : |a*(measurements f x i N t).errP| ≤
      slopeFactor * (4*rat (f.tr x) i N*(f.tr x).side i ^ 4) * ε) :
    Trace f x i N (total t) a q (3*ε) := by
  refine Errors.of_parts ?_ scale plain magnetic (recenter f x i N t)
  rw [total_read]
  exact contact_sum _ ct

theorem Trace.fit (h : Trace f x i N Q a q ε)
    (hs : speed f x i N = 1) (hr : 0 < rat (f.tr x) i N) :
    |a * energy (f.tr x) i N - q| ≤ 2*ε := by
  have hV := pow_pos (side_pos (fam := f) x i) 4
  have hc : 0 < slopeFactor := by unfold slopeFactor; positivity
  have k := split f x i N (standard Q)
  rw [hs,neg_one_mul,total_standard] at k
  rw [finite_energy,units]
  exact Errors.control h hc hr hV k

end SectorGap.FiniteCell

#print axioms SectorGap.FiniteCell.Trace.of_parts
#print axioms SectorGap.FiniteCell.Trace.fit
