import SeaDisk.TraceNorm
import ThermalWords.TraceFree

/-! The anti-Hermitian part of Wilson X is an exact commutator with the difference of the two chiral involutions. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01
open XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
open TwistedVacuum ThermalWords BoundaryWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {μ ν : Fin 4} {i j : Slot n} {x y : Site n}

theorem commutes_sign (h : gaugeDensity β U ≠ 0) :
    wilsonH U * polarity (wilsonH U) = polarity (wilsonH U) * wilsonH U := by
  let e := actual_wilson_hermitian U
  have t : wilsonH U = spec e.eigenvectorUnitary.val e.eigenvalues := e.spectral_theorem
  rw [actual_polarity_is_spectral_sign β U h]
  conv_lhs => lhs; rw [t]
  conv_rhs => rhs; rw [t]
  rw [spec_mul _ e.eigenvectorUnitary.property.1,spec_mul _ e.eigenvectorUnitary.property.1,
    mul_comm]

theorem chir_wilson (U : Config n) : chir * wilsonH U = wilsonX U := by
  rw [wilsonH,← mul_assoc,actual_chir_sq,one_mul]

theorem chir_difference (U : Config n) :
    chir - polarity (wilsonH U) = chir*(1-overlap U) + chir*(1-overlap U) := by
  simp only [overlap,mul_sub,mul_one,mul_smul_comm,mul_add,← mul_assoc,actual_chir_sq,one_mul]
  module

theorem skew_identity (h : gaugeDensity β U ≠ 0) :
    let A := wilsonH U * (chir - polarity (wilsonH U))
    A - star A = star (wilsonX U) - wilsonX U := by
  have a : star (wilsonH U) = wilsonH U := (actual_wilson_hermitian U).eq
  dsimp only
  rw [← chir_wilson,star_mul,star_sub,actual_chir_star,actual_polarity_star β U h,a,
    star_mul,a,actual_chir_star,mul_sub,sub_mul,commutes_sign h]
  abel

#print axioms SeaDisk.commutes_sign
#print axioms SeaDisk.chir_wilson
#print axioms SeaDisk.chir_difference
#print axioms SeaDisk.skew_identity

end SeaDisk
end
