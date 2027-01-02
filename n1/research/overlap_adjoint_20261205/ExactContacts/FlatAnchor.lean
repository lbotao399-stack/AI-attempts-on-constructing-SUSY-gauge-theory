import ExactContacts.KineticAnchor
import LinkVolume.FlatSkew

/-!
# A constant per site at the actual four-AP configuration
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU2FlatKinetic XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1AdjointAlgebraU01
variable {n : ℕ} [NeZero n]
open XuGap.ActualU2FlatInvertibility XuGap.ActualU2GWAlgebra
open XuGap.ActualU2PfaffianBinomial

theorem flat_anchor (g : Geometry) :
    ((1/64:ℝ)^12)^(g.n^4) ≤ ‖(overlap (identityConfig g.n)).det‖ := by
  let U := identityConfig g.n
  let B := binMatrix (slack (wilsonH U))
  have a : gaugeDensity 0 U ≠ 0 := (identity_gauge_positive 0).ne'
  obtain ⟨A,e,r⟩ := LinkVolume.binom_inverse a
  have m : 1 ≤ ‖B.det‖ := by
    have s : ‖A.det‖ * ‖B.det‖ = 1 := by
      rw [←norm_mul,←Matrix.det_mul,show A*B = 1 from e,Matrix.det_one,norm_one]
    exact s.ge.trans (mul_le_of_le_one_left (norm_nonneg _) (det_contraction r))
  have b : (1/2:ℝ)^Fintype.card (Slot g.n) ≤ ‖(kinetic g.n * B).det‖ := by
    rw [Matrix.det_mul,norm_mul]
    exact (kinetic_anchor g).trans (le_mul_of_one_le_right (norm_nonneg _) m)
  have c := anti_det (flat_overlap_unit g 0) (actual_overlap_normal 0 U a)
  rw [show kinetic g.n * B = _ from LinkVolume.flat_skew,Matrix.det_smul,norm_mul,norm_pow,
    Complex.norm_ofNat] at b
  have t := b.trans (mul_le_mul_of_nonneg_left c (by positivity))
  rw [←mul_assoc,←mul_pow,←div_le_iff₀' (by positivity),←div_pow,
    show (1/2:ℝ)/(16*2) = 1/64 by norm_num,
    show Fintype.card (Slot g.n) = 12*g.n^4 by simp [Slot,Site]; ring,pow_mul] at t
  exact t

end ExactContacts.Radial
