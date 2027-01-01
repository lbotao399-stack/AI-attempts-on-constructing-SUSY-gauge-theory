import ChargeLimit.JointLaw.Weight

/-! Two-step translation invariance turns the packed sum into a single physical log test, with the original six ordered components. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean dir rank vertices pivots square changeAt hit miss pivot)
open Haar (Edge Face)
open Plaquettes (rows marked marks frame axes place turn_cont move)
variable {N : ℕ+} {i j k d : Fin 4} {β r s t u A B C R : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)}
  {e f : Edge (N*2)} {σ : Equiv.Perm (Fin 4)} {p q : Face}
variable {W F G : Fan → ℝ} {X Y : Fan} {τ : ℝ}

def observe (W : Fan → ℝ) (y : Paper.Lattice (N*2)) (U : GaugeField (N*2)) :=
  W (starAt y U)

def probe (W : Fan → ℝ) (y : Paper.Lattice (N*2)) (U : GaugeField (N*2)) :=
  Real.log (1 + observe W y U)

lemma observe_cont (hw : Continuous W) (y : Paper.Lattice (N*2)) : Continuous (observe W y) :=
  hw.comp (star_cont _)

lemma probe_cont (hw : Continuous W) (hn : ∀ X, 0 ≤ W X)
    (y : Paper.Lattice (N*2)) : Continuous (probe W y) :=
  (continuous_const.add (observe_cont hw _)).log fun _ =>
    (add_pos_of_pos_of_nonneg zero_lt_one (hn _)).ne'

def aggregate (σ : Equiv.Perm (Fin 4)) (W : Fan → ℝ) (y : Paper.Lattice (N*2))
    (U : GaugeField (N*2)) :=
  ∑ x ∈ rows N, probe W y (move (axes σ N (reflect x)) U)

lemma aggregate_cont (σ : Equiv.Perm (Fin 4)) (hw : Continuous W) (hn : ∀ X, 0 ≤ W X)
    (y : Paper.Lattice (N*2)) : Continuous (aggregate σ W y) :=
  continuous_finsetSum _ fun _ _ => (probe_cont hw hn _).comp (Plaquettes.move_cont _)

lemma aggregate_mean (β : ℝ) (hc : IsCutoff c) (σ : Equiv.Perm (Fin 4))
    (hw : Continuous W) (hn : ∀ X, 0 ≤ W X) (y : Paper.Lattice (N*2)) :
    mean β c (aggregate σ W y) = (rows N).card * mean β c (probe W y) := by
  have he := probe_cont hw hn y
  unfold aggregate
  rw [Plaquettes.sum β hc (rows N) (fun x U => probe W y (move (axes σ N (reflect x)) U))
    (fun _ _ => he.comp (Plaquettes.move_cont _))]
  simp only [Plaquettes.move,Plaquettes.translate_mean β hc _ he,Finset.sum_const,nsmul_eq_mul]

lemma aggregate_exp (σ : Equiv.Perm (Fin 4)) (hn : ∀ X, 0 ≤ W X)
    (y : Paper.Lattice (N*2)) (U : GaugeField (N*2)) :
    Real.exp (aggregate σ W y U) = trial σ W (reframe σ y U) := by
  rw [aggregate,Real.exp_sum,trial]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [probe,observe,Real.exp_log (add_pos_of_pos_of_nonneg zero_lt_one (hn _)),cluster_eq]

end ChargeLimit.JointLaw
