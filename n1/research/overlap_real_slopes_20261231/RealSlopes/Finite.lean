import RealSlopes.Data
import FirstPeriod.Model

/-! The real quotient is smooth at each physical coupling by the finite partition integrals. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {X : Model}

open Recon Recon.OnePt

theorem physical_smooth (fam : CouplingFamily) (δ : ℝ) (i N : ℕ) :
    DifferentiableAt ℝ (ratio ((fam.tr δ).size i N)) ((fam.tr δ).β i N) := by
  let n := (fam.tr δ).size i N
  let β := (fam.tr δ).β i N
  have a : DifferentiableAt ℝ (fun t : ℝ => (zA n t).re) β :=
    (((partitionHolomorphic n).1 β).hasDerivAt.real_of_complex).differentiableAt
  have p : DifferentiableAt ℝ (fun t : ℝ => (zP n t).re) β :=
    (((partitionHolomorphic n).2 β).hasDerivAt.real_of_complex).differentiableAt
  have h : 0 < (zA n β).re := by
    rw [zA_real]
    exact (ZA_eq fam δ i N).2 ▸ (ZA_eq fam δ i N).1
  simpa only [ratio, zA_real, zP_real, n, β] using p.div a h.ne'

theorem original_smooth {fam : CouplingFamily} (S : Disk fam) {k K : ℕ} {C₁ : ℝ}
    (i N : ℕ) (x : ℝ) (hx : x ∈ Ioo fam.lo fam.hi) :
    DifferentiableAt ℝ ((S.model k K C₁).q i N) (S.b i N x).re := by
  simp only [Disk.model, S.b_eq i N x (Ioo_subset_Icc_self hx), Complex.ofReal_re,
    ratio_congr (size_common fam fam.lo x i N)]
  exact physical_smooth fam x i N

end RealSlopes

#print axioms RealSlopes.physical_smooth
#print axioms RealSlopes.original_smooth
