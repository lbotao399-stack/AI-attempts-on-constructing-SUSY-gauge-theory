import ChargeLimit.ForestWilson
import ChargeLimit.Plaquettes.Pack
import ChargeLimit.Bulk.Mean

/-! One transverse step costs one plaquette. The comparison action is always that of the original fine links. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatGauge

open Force (chord action)
open Bulk (count)
variable {N : ℕ+} {V : GaugeField N} {U : GaugeField (N*2)}
  {x : Paper.Lattice N} {i j : Fin 4} {L : ℕ+} {r : ℕ} {a b d δ ε : ℝ}

def line (V : GaugeField N) (i : Fin 4) := ∑ x, chord (V (x,i)) ^ 2

def plane (V : GaugeField N) (i j : Fin 4) := ∑ x, chord (plaquette V x i j) ^ 2

lemma line_nn (V : GaugeField N) (i : Fin 4) : 0 ≤ line V i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma plane_nn (V : GaugeField N) (i j : Fin 4) : 0 ≤ plane V i j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma invariant (g : Paper.Lattice N → SU2) (V : GaugeField N) (i j : Fin 4) :
    plane (gaugeTransform g V) i j = plane V i j := by
  simp only [plane,plaquette_gauge,Forest.su.conj]

lemma swap (V : GaugeField N) (i j : Fin 4) : plane V i j = plane V j i := by
  have he (x : Paper.Lattice N) : plaquette V x i j = (plaquette V x j i)⁻¹ :=
    Forest.loop_swap V x j i
  simp only [plane,he,Forest.su.inv]

open Step17Prep.Finite in
lemma proper (U : GaugeField (N*2)) (h : i < j) :
    plane (fermionLinks U) i j ≤ 8 * action U := by
  have ht := Plaquettes.pack_large h 0 U
  simp only [Plaquettes.large,Plaquettes.move,fermionLinks_translate,plaquette_translate,
    zero_add] at ht
  exact ht

theorem curvature (U : GaugeField (N*2)) (i j : Fin 4) :
    plane (fermionLinks U) i j ≤ 8 * action U := by
  rcases lt_trichotomy i j with h|h|h
  · exact proper U h
  · subst j
    simpa [plane,plaquette,Forest.su.unit] using
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (Bulk.action_nn U))
  rw [swap]
  exact proper U h

end ChargeLimit.FlatGauge
