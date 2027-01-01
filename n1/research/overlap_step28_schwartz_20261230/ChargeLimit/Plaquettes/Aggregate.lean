import ChargeLimit.Plaquettes.Probe

/-! Average the logarithmic probe over all retained rows using only coarse translation invariance. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean scale Estimates)
open Minor (fermionic)
variable {N : ℕ+} {i j k : Fin 4} {β r s t u d A B C : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)} {L : Ordered.Regulators}
open Haar (Edge)
open Bulk (dir rank vertices pivots square changeAt hit miss pivot)
variable {e f : Edge (N*2)}
open Gibbs (kernel gaussian)
variable {w : SU2 → ℝ} {b : Bool}
variable {σ : Equiv.Perm (Fin 4)} {a : Paper.Lattice (N*2)}

lemma aggregate_cont (hw : Continuous w) (hn : ∀ g, 0 ≤ w g) (b : Bool)
    (σ : Equiv.Perm (Fin 4)) (y : Paper.Lattice (N*2)) (i : Fin 4) :
    Continuous (aggregate w b σ y i) :=
  continuous_finsetSum _ fun x _ =>
    (probe_cont hw hn b y _ _).comp (move_cont (axes σ N x))

lemma aggregate_mean (β : ℝ) (hc : IsCutoff c) (hw : Continuous w)
    (hn : ∀ g, 0 ≤ w g) (b : Bool) (σ : Equiv.Perm (Fin 4))
    (y : Paper.Lattice (N*2)) (i : Fin 4) :
    mean β c (aggregate w b σ y i) = (rows N).card * mean β c (probe w b y (σ i) (σ 0)) := by
  have he := probe_cont hw hn b y (σ i) (σ 0)
  unfold aggregate
  rw [sum β hc (rows N) (fun x U => probe w b y (σ i) (σ 0) (move (axes σ N x) U))
    (fun x _ => he.comp (move_cont (axes σ N x)))]
  simp only [move,translate_mean β hc _ he,Finset.sum_const,nsmul_eq_mul]

lemma compare (K : Force.Collar c) (hb : 0 < β) (hn : ∀ g, 0 ≤ w g)
    (b : Bool) (σ : Equiv.Perm (Fin 4)) (a : Paper.Lattice (N*2)) (hi : i ≠ 0)
    (U : GaugeField (N*2)) :
    Real.exp (aggregate w b σ a i U) * Contact.density β c U ≤
      pre K N β * mixed (β/2) w b i (frame σ a U) := by
  rw [aggregate_exp hn,mul_comm]
  refine (mul_le_mul_of_nonneg_right (rotated K hb σ a U) (trial_nn hn _ _ _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (increase (by positivity) hn b hi _) (pre_pos _ _ _).le

end ChargeLimit.Plaquettes
