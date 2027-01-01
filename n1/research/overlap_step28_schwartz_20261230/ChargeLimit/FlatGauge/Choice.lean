import ChargeLimit.FlatGauge.Other

/-! The existence choice takes place at a single configuration. No field-dependent change of variables is used in an integral. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatGauge

open Force (chord action)
open Bulk (count)
variable {N : ℕ+} {V : GaugeField N} {U : GaugeField (N*2)}
  {x : Paper.Lattice N} {i j : Fin 4} {L : ℕ+} {r : ℕ} {a b d δ ε : ℝ}

variable {s : Finset (Fin 4)}

def error (N L : ℕ+) (a : ℝ) := 8 * (count N:ℝ) / L.val + 64 * (L.val:ℝ)^2 * a

lemma error_nn (N L : ℕ+) (ha : 0 ≤ a) : 0 ≤ error N L a := by
  unfold error
  positivity

lemma choose (h : L.val ≤ N.val) (hi : i ∉ s) (he : ∀ j, plane V i j ≤ 8*a) (ha : 0 ≤ a) :
    ∃ g : Paper.Lattice N → SU2,
      amount (gaugeTransform g V) (insert i s) ≤ 2 * amount V s + error N L a := by
  let b := 2 * amount V s + error N L a
  have hh : ∑ z : ZMod L.val, amount (sweep (L:=L) V i z) (insert i s) ≤
      ∑ _ : ZMod L.val, b := by
    have hi' (W : GaugeField N) : amount W (insert i s) = line W i + amount W s :=
      Finset.sum_insert hi
    simp only [hi',Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
    refine (add_le_add (axial_cost V h i) (others L hi he ha)).trans_eq ?_
    unfold b error
    have hp := positive L
    rw [mul_add (L.val:ℝ) (2 * amount V s) (_ / _ + _),mul_add (L.val:ℝ) (_ / _),
      mul_div_cancel₀ _ hp.ne']
    ring
  obtain ⟨z,_,hz⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hh
  exact ⟨rotation (L:=L) V i z,hz⟩

end ChargeLimit.FlatGauge
