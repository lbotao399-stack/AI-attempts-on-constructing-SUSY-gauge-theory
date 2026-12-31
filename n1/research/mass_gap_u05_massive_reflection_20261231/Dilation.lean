import LinkVolume.Result

/-! A real generator dilation respects both the SU(2) frame and the reflected word order. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate ComplexOrder
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords ThermalWords BoundaryWords
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {U : Config n}
variable {β u m s r t η : ℝ} {a : Fin 4} {d : ℕ}
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open LatticeMove
open XuGap.ActualU2SpinReality XuGap.ActualU1AdmittedPolarityU01
variable {c : ℂ} {X Y : Obs n}

omit [NeZero n] in
theorem dilate_slot (c : ℂ) (j : Slot n) :
    rescale n c (FreeAlgebra.ι ℂ j) = c • FreeAlgebra.ι ℂ j :=
  FreeAlgebra.lift_ι_apply _ _

omit [NeZero n] in
theorem inverse_scale (hc : c ≠ 0) (X : Obs n) :
    rescale n c⁻¹ (rescale n c X) = X := by
  suffices (rescale n c⁻¹).comp (rescale n c) = AlgHom.id ℂ (Obs n) from
    DFunLike.congr_fun this X
  apply FreeAlgebra.hom_ext
  funext i
  simp only [Function.comp_apply,AlgHom.comp_apply,dilate_slot,map_smul,smul_inv_smul₀ hc,
    AlgHom.id_apply]

omit [NeZero n] in
theorem change_scale (g : Site n → SU2) (c : ℂ) (X : Obs n) :
    changeSlots g (rescale n c X) = rescale n c (changeSlots g X) := by
  suffices (changeSlots g).comp (rescale n c) = (rescale n c).comp (changeSlots g) from
    DFunLike.congr_fun this X
  apply FreeAlgebra.hom_ext
  funext ⟨x,α,b⟩
  simp only [Function.comp_apply,AlgHom.comp_apply,dilate_slot,map_smul,change_slot,
    map_sum,Finset.smul_sum,smul_comm c]

theorem mirror_scale (a : Fin 4) (r : ℝ) (X : Obs n) :
    linkStar a (rescale n r X) = rescale n r (linkStar a X) := by
  induction X using FreeAlgebra.induction ℂ (Slot n) with
  | grade0 c => rw [AlgHom.commutes,link_scalar,AlgHom.commutes]
  | grade1 i =>
    rcases i with ⟨x,α,b⟩
    simp only [dilate_slot,map_smulₛₗ,Complex.conj_ofReal,
      link_slot,map_sum,map_smul,Finset.smul_sum,RingHom.id_apply,smul_comm (r:ℂ)]
  | mul X Y hx hy => rw [map_mul,link_product,hx,hy,link_product,map_mul]
  | add X Y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

#print axioms MassBridge.dilate_slot
#print axioms MassBridge.inverse_scale
#print axioms MassBridge.change_scale
#print axioms MassBridge.mirror_scale

end MassBridge
end
