import ExactContacts.KernelRead

/-!
# The spin structure of the kernel projector

Only the positive chiral block is used. In particular, the
row sum below can be obtained without a choice of paired basis.
-/

noncomputable section
open Filter Topology
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open scoped ComplexOrder
omit [NeZero n] in
section
variable {D : Op n} (r : Reachable D)
include r

theorem Reachable.equal (p : Point n) :
    zeroProjection D (first p) (first p) = zeroProjection D (second p) (second p) :=
  tendsto_nhds_unique ((r.gram_limit (first_pos p) (first_pos p)).congr'
    (r.mono fun m u => congrArg ((m:ℂ) * ·) (equal_diag u p)))
    (r.gram_limit (second_pos p) (second_pos p))

theorem Reachable.vanish (p : Point n) :
    zeroProjection D (first p) (second p) = 0 := by
  refine tendsto_nhds_unique (r.gram_limit (first_pos p) (second_pos p)) ?_
  exact tendsto_const_nhds.congr' (r.mono fun m u => by dsimp only; rw [off_diag u p,mul_zero])

theorem Reachable.exchange (p q : Point n) :
    zeroProjection D (first p) (second q) = -zeroProjection D (first q) (second p) ∧
    zeroProjection D (second p) (first q) = -zeroProjection D (second q) (first p) := by
  constructor
  · refine tendsto_nhds_unique (r.entry _ _) ((r.entry _ _).neg.congr' (r.mono fun m u => ?_))
    have k := reverse_column u (first p) (first q)
    rw [charge_left,charge_left,neg_neg] at k
    dsimp only
    rw [← k,mul_neg,neg_neg]
  refine tendsto_nhds_unique (r.entry _ _) ((r.entry _ _).neg.congr' (r.mono fun m u => ?_))
  have k := reverse_column u (second p) (second q)
  rw [charge_right,charge_right] at k
  dsimp only
  rw [k,mul_neg]

theorem Reachable.symm (p q : Point n) :
    minor (zeroProjection D) p q = minor (zeroProjection D) q p := by
  unfold minor
  rw [(r.exchange p q).1,(r.exchange p q).2]
  ring

theorem Reachable.diagonal (p : Point n) : minor (zeroProjection D) p p = 0 := by
  rw [minor,r.vanish,zero_mul,sub_self,sub_zero]

theorem Reachable.positive (p q : Point n) :
    0 ≤ (minor (zeroProjection D) p q).re ∧ 0 = (minor (zeroProjection D) p q).im := by
  have b : (zeroProjection D).PosSemidef := by
    simpa only [projection_star,projection_sq] using
      Matrix.posSemidef_conjTranspose_mul_self (zeroProjection D)
  exact Complex.nonneg_iff.mp
    (two_columns b _ _ (first q) (r.equal p) (r.vanish p))

end

end ExactContacts.Marked
