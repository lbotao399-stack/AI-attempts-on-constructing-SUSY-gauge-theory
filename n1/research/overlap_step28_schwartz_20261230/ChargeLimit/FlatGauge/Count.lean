import ChargeLimit.FlatGauge.Seams

/-! The exact seam cost is independent of direction and comes from translation of one coordinate. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatGauge

open Force (chord action)
open Bulk (count)
variable {N : ℕ+} {V : GaugeField N} {U : GaugeField (N*2)}
  {x : Paper.Lattice N} {i j : Fin 4} {L : ℕ+} {r : ℕ} {a b d δ ε : ℝ}

lemma fee_total {n : ℕ} [NeZero n] (a : ZMod n) :
    ∑ z : ZMod n, fee (a+z) = 4 :=
  (Equiv.sum_comp (Equiv.addLeft a) fee).trans (Fintype.sum_ite_eq' (-1) (fun _ => 4))

lemma shift (N : ℕ+) (i : Fin 4) (z : ZMod N.val) :
    ∑ x : Paper.Lattice N, fee (x i + z) = ∑ x : Paper.Lattice N, fee (x i) := by
  have hs := Equiv.sum_comp (Equiv.addRight (Pi.single i z : Paper.Lattice N))
    (fun x => fee (x i))
  simpa only [Equiv.coe_addRight,Pi.add_apply,Pi.single_eq_same] using hs

lemma wrap (N : ℕ+) (i : Fin 4) :
    (N.val:ℝ) * ∑ x : Paper.Lattice N, fee (x i) = 4 * count N := by
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun z _ => shift N i z)
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,Finset.sum_comm] at hs
  rw [← hs]
  simp only [fee_total,Finset.sum_const,Finset.card_univ,TreeHaar.card_sites,nsmul_eq_mul,
    count,mul_comm]

lemma wrap_le (h : L.val ≤ N.val) (i : Fin 4) :
    (L.val:ℝ) * ∑ x : Paper.Lattice N, fee (x i) ≤ 4 * count N :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
    (Finset.sum_nonneg fun _ _ => fee_nn _)).trans_eq (wrap N i)

end ChargeLimit.FlatGauge
