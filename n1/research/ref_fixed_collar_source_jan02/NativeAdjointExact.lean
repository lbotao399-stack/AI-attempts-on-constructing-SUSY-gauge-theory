import YM.CF.Lattice.Slow
set_option autoImplicit false
noncomputable section
namespace YM.CF.Lat.AdjointExact
open Lattice SU SU.Pair
open scoped Matrix.Norms.L2Operator MatrixOrder Topology BigOperators Kronecker Matrix
attribute [local instance] opCStarAlgebra
/-- The old native Slow.inter_hop can be sharpened to exact equality for
the adjoint constant donor; no slow-field approximation is used. -/
lemma inter_hop_adj_exact {N : Side} (cut : Site N) (U : Bkg N)
    (v : Site N → Vect) (i : Axis) :
    shift matter U cut i * Cfield v = Cfield v * cc (shift matter U cut i) := by
  unfold Cfield shift
  rw [jump_cc,jump_mul,jump_mul,Equiv.refl_trans,Equiv.trans_refl]
  congr 1
  funext x
  rw [hop_mult]
  rfl

/-- Exact antiunitarity of the original native massless sign projector,
using the native finite-Wilson-kernel band estimate with error zero. -/
lemma projector_pair_exact {N : Side} (cut : Site N) (U : Bkg N)
    (v : Site N → Vect) (hv : ∀ x, ‖v x‖=1)
    (hp : PlaqBound matter U (1/60)) :
    (projector (frame matter U cut).H)*Cfield v =
      Cfield v*cc (projector (frame matter U cut).H) := by
  let W := frame matter U cut
  let G : UNI (Tx N Slot) := ⟨Cfield v,C_unit v hv⟩
  have hi (i) : skewError G (W.inc i) (0+0) := by
    have ht : skewError G (W.T i) 0 := by
      unfold skewError
      change ‖shift matter U cut i*Cfield v-Cfield v*cc (shift matter U cut i)‖ ≤ 0
      rw [inter_hop_adj_exact,sub_self,norm_zero]
    have hx := (skewError.one G).diff (skewError.half (ht.add ht.orth))
    rw [zero_add] at hx
    apply skewError.add hx
    exact (skewError.half (ht.diff ht.orth)).times
      (inter_spin v _ (spinJ_inter i)) (W.gamma_norm _)
  have hb := (skewError.one G).neg.add (skewError.collect _ hi)
  rw [zero_add] at hb
  have he : skewError G W.H (4*(0+0)) :=
    hb.times (inter_spin v _ spinJ_grading) W.chir_norm
  have hp0 := ((band _ _ _ hp).antiunitary G).trans
    (mul_le_mul_of_nonneg_left he (show (0:ℝ)≤16400 by norm_num))
  change ‖(projector W.H)*Cfield v-Cfield v*cc (projector W.H)‖ ≤ 16400*(4*(0+0)) at hp0
  have hz : ‖(projector W.H)*Cfield v-Cfield v*cc (projector W.H)‖ ≤ 0 := by simpa using hp0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)


#print axioms inter_hop_adj_exact
#print axioms projector_pair_exact
end YM.CF.Lat.AdjointExact
