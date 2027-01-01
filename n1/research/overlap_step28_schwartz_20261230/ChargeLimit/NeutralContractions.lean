import ChargeLimit.NeutralChiral

/-! A simultaneous contraction factors over a right pair precisely
under the stated vanishing of the two cross derivatives. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Neutral
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta)
open Contact (C weighted)
open Finite (IndexWindow MatrixZ letters)
open Sector (Homogeneous charge Degree)
variable {N : ℕ+} {j : ℕ} {X Y : Grassmann N} {p q : Component N}
  {β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {u v : Bool}

lemma append (X : Grassmann N) (p : Component N) :
    undo N (X * gluino p) = undo N X * gluino p - undo N (delta p X) := by
  rw [undo,Contact.wick_insert,Center.delta_eq,map_sum,sub_eq_add_neg]
  simp only [one_mul,map_smul,← Finset.sum_neg_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun q _ => ?_)
  rw [Center.skew p q,neg_smul,neg_neg]

lemma pair (hp : delta p X = 0) (hq : delta q X = 0) :
    undo N (X * (gluino p * gluino q)) = undo N X * undo N (gluino p * gluino q) := by
  rw [← mul_assoc,append,append,hp,map_zero,sub_zero,Center.delta_gen,hq,
    zero_mul,sub_zero,map_smul,mul_assoc,append,Center.delta_single,map_smul,
    undo,Contact.wick_gen,Contact.wick_unit,mul_sub,mul_smul_comm,mul_one]

end ChargeLimit.Neutral
