import ThermalWords.EveryPolynomial

/-! Adjust each source before applying the ordered contact expansion. The two operations do not commute. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords XuGap.ActualU2SpinReality
open LatticeGap LatticeDag.Ordered LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate

variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

def rescale (n : ℕ) (c : ℂ) : Obs n →ₐ[ℂ] Obs n :=
  FreeAlgebra.lift ℂ (fun i => c • FreeAlgebra.ι ℂ i)

theorem scale_eval (x : Slot n → A) (c : ℂ) (P : Obs n) :
    polynomial x (rescale n c P) = polynomial (c • x) P := by
  suffices (polynomial x).comp (rescale n c) = polynomial (c • x) from
    DFunLike.congr_fun this P
  apply FreeAlgebra.hom_ext
  funext i
  simp [polynomial,rescale]

theorem scale_drop (x : Slot n → A) {r : ℂ} (hr : r ≠ 0) (P : Obs n) :
    polynomial (r • x) (rescale n r⁻¹ P) = polynomial x P := by
  rw [scale_eval,inv_smul_smul₀ hr]

theorem rescale_one (P : Obs n) : rescale n 1 P = P := by
  suffices rescale n 1 = AlgHom.id ℂ (Obs n) from DFunLike.congr_fun this P
  apply FreeAlgebra.hom_ext
  funext i
  simp [rescale]

#print axioms ThermalWords.rescale
#print axioms ThermalWords.scale_eval
#print axioms ThermalWords.scale_drop
#print axioms ThermalWords.rescale_one

end ThermalWords
end
