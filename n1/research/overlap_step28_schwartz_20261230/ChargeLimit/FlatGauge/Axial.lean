import ChargeLimit.FlatGauge.Count

/-! The axial link sum averaged over the cuts costs at most eight times the volume divided by the chosen length. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatGauge

open Force (chord action)
open Bulk (count)
variable {N : ℕ+} {V : GaugeField N} {U : GaugeField (N*2)}
  {x : Paper.Lattice N} {i j : Fin 4} {L : ℕ+} {r : ℕ} {a b d δ ε : ℝ}

theorem axial_cost (V : GaugeField N) (h : L.val ≤ N.val) (i : Fin 4) :
    ∑ z : ZMod L.val, line (sweep (L:=L) V i z) i ≤ 8 * count N := by
  let a := fun x : Paper.Lattice N => (↑(x i).val : ZMod L.val)
  have hs : ∑ z : ZMod L.val, line (sweep (L:=L) V i z) i ≤
      ∑ z : ZMod L.val, ∑ x : Paper.Lattice N, (fee (x i) + fee (a x+z)) :=
    Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun x _ => seam (L:=L) V i x z
  refine hs.trans ?_
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,Finset.sum_comm
    (f:=fun z x => fee (a x+z))]
  simp only [fee_total,Finset.sum_const,Finset.card_univ,TreeHaar.card_sites,nsmul_eq_mul]
  have hw := wrap_le h i
  unfold count at *
  linarith only [hw]

def amount (V : GaugeField N) (s : Finset (Fin 4)) := ∑ i ∈ s, line V i

lemma amount_nn (V : GaugeField N) (s : Finset (Fin 4)) : 0 ≤ amount V s :=
  Finset.sum_nonneg fun _ _ => line_nn _ _

end ChargeLimit.FlatGauge
