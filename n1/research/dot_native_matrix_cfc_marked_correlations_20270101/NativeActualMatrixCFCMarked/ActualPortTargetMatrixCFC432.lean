import ActualPortTargetMatrixFrame432
import ActualPortOriginalMarkedOrdinaryTarget432
import Mathlib.Data.Real.Sign

/-! The original Paper.Step02 overlap CFC definition agrees with the
actual matrix-frame overlap under the original Guard. The polarity
calculus proof is the literal source argument from Step02, with only
its local name changed. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.Lattice Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Kronecker
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 600000

theorem actualPortTargetPolarityCFC432 {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Op n} (h : Safe A) :
    polarity A=cfc Real.sign A := by
  have e : A.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr h.self
  have s : A=spectral e.eigenvectorUnitary e.eigenvalues := e.spectral_theorem
  rw [e.cfc_eq]
  have p : polarity (spectral e.eigenvectorUnitary e.eigenvalues)=
      spectral e.eigenvectorUnitary (signRoles e.eigenvalues) := polarity_spectral _ _ (by rw [← s]; exact h)
  rw [← s] at p
  rw [p]
  have q : signRoles e.eigenvalues=Real.sign ∘ e.eigenvalues := by
    funext i
    have hi := h.eig_lower s i
    change (if 0<e.eigenvalues i then (1:ℝ) else -1)=Real.sign (e.eigenvalues i)
    split_ifs with g
    · rw [Real.sign_of_pos g]
    rw [Real.sign_of_neg]
    exact lt_of_le_of_ne (not_lt.mp g) (by intro z;rw [z] at hi;norm_num at hi)
  rw [q];rfl

/-- Exact overlap CFC expression on the literal actual physical target
H and grading, even though the native construction uses spectral data. -/
def actualPortMatrixCFCOverlap432 {N:Side}(cut:Site N)(U:TargetNativeGaugeField N):Op (Tx N (Fin 3)):=
  (1/2:ℝ) • (1+spin N (Fin 3) grading*
    cfc Real.sign (frame actualPortTargetMatrixAdjointHom432 U cut).H)

theorem actualPortTargetMatrixCFC432 {N:Side}(U:TargetNativeGaugeField N)(d:Site N)
    (h:Safe (frame actualPortTargetMatrixAdjointHom432 U d).H):
    actualPortMatrixCFCOverlap432 d U=(frame actualPortTargetMatrixAdjointHom432 U d).overlap:=by
  unfold actualPortMatrixCFCOverlap432 WilsonFrame.overlap
  rw [←actualPortTargetPolarityCFC432 h]
  rfl

end
end Paper
#print axioms Paper.actualPortTargetPolarityCFC432
#print axioms Paper.actualPortTargetMatrixCFC432
