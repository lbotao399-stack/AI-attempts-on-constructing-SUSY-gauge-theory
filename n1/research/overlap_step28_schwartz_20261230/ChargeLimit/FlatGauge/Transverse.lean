import ChargeLimit.FlatGauge.Range

/-! A uniform choice of the cut yields a uniform transport length at each site, including when the period has a remainder. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatGauge

open Force (chord action)
open Bulk (count)
variable {N : ℕ+} {V : GaugeField N} {U : GaugeField (N*2)}
  {x : Paper.Lattice N} {i j : Fin 4} {L : ℕ+} {r : ℕ} {a b d δ ε : ℝ}

lemma uniform (L : ℕ+) (i : Fin 4) (x : Paper.Lattice N) (f : ℕ → ℝ) :
    ∑ z : ZMod L.val, f (depth (L:=L) i z x) = ∑ z : ZMod L.val, f z.val :=
  Equiv.sum_comp (Equiv.addLeft (↑(x i).val : ZMod L.val)) (fun z => f z.val)

theorem transverse (V : GaugeField N) (L : ℕ+) (h : i ≠ j) :
    ∑ z : ZMod L.val, line (sweep (L:=L) V i z) j ≤
      L.val * (2 * line V j + 2 * (L.val:ℝ)^2 * plane V i j) := by
  have he (x : Paper.Lattice N) : ∑ z : ZMod L.val, chord (sweep (L:=L) V i z (x,j)) ^ 2 =
      ∑ z : ZMod L.val, chord (along V i z.val (x,j)) ^ 2 := by
    simp only [across V h]
    exact uniform L i x (fun r => chord (along V i r (x,j)) ^ 2)
  conv_lhs =>
    unfold line
    rw [Finset.sum_comm]
    simp only [he]
    rw [Finset.sum_comm]
  have hb := Finset.sum_le_card_nsmul Finset.univ (fun z : ZMod L.val => line (along V i z.val) j)
    _ (fun z _ => range_bound (L:=L) V i j (ZMod.val_lt z).le)
  rw [nsmul_eq_mul,Finset.card_univ,ZMod.card] at hb
  exact hb

end ChargeLimit.FlatGauge
