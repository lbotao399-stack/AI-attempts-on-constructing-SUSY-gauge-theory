import ChargeLimit.FlatGauge.Weight

/-! The total transverse cost of a fixed transport length is controlled uniformly through the chosen block width. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatGauge

open Force (chord action)
open Bulk (count)
variable {N : ℕ+} {V : GaugeField N} {U : GaugeField (N*2)}
  {x : Paper.Lattice N} {i j : Fin 4} {L : ℕ+} {r : ℕ} {a b d δ ε : ℝ}

lemma positive (L : ℕ+) : (0:ℝ) < L.val := by exact_mod_cast L.pos

lemma compress {t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d)
    (ht : 0 ≤ t) (hu : t ≤ d) (he : ε / (d+t) ≤ a / d + t*b) :
    ε ≤ 2 * a + 2*d^2*b := by
  have h₁ : a/d + t*b ≤ a/d + d*b := add_le_add le_rfl (mul_le_mul_of_nonneg_right hu hb)
  have h₂ : d+t ≤ d+d := add_le_add le_rfl hu
  have h₃ := (div_le_iff₀ (add_pos_of_pos_of_nonneg hd ht)).mp he
  refine h₃.trans ((mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq ?_)
  field_simp
  ring

theorem range_bound (V : GaugeField N) (i j : Fin 4) (h : r ≤ L.val) :
    line (along V i r) j ≤ 2 * line V j + 2 * (L.val:ℝ)^2 * plane V i j := by
  have hv := positive L
  have hp := plane_nn V i j
  have hg := line_nn V j
  have h' : (r:ℝ) ≤ L.val := by exact_mod_cast h
  exact compress hg hp hv (Nat.cast_nonneg _) h' (advance V i j r hv)

def depth (i : Fin 4) (z : ZMod L.val) (x : Paper.Lattice N) : ℕ :=
  ((↑(x i).val : ZMod L.val) + z).val

def rotation (V : GaugeField N) (i : Fin 4) (z : ZMod L.val) : Paper.Lattice N → SU2 :=
  fun x => back V i (depth (L:=L) i z x) x

def sweep (V : GaugeField N) (i : Fin 4) (z : ZMod L.val) :=
  gaugeTransform (rotation (L:=L) V i z) V

lemma across (V : GaugeField N) (h : i ≠ j) (z : ZMod L.val) (x : Paper.Lattice N) :
    sweep (L:=L) V i z (x,j) = along V i (depth (L:=L) i z x) (x,j) := by
  simp only [sweep,rotation,gaugeTransform,along,depth,Bulk.fixed_coord _ h]

end ChargeLimit.FlatGauge
