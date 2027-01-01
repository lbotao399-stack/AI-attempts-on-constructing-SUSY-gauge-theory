import ChargeLimit.JointLaw.Bump

/-! Continuous predictions of the color vector using only the other five faces. The vector need not lie in a chart. -/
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
open Plaquette (component)
open Plaquettes (deviation width spike)
variable {g h : SU2} {v : Fin 3 → ℝ}

structure Predictor (p : Face) where
  value : Fan → Fin 3 → ℝ
  cont : Continuous value
  fixed : ∀ X g, value (Function.update X p g) = value X

def Predictor.error (P : Predictor p) (X : Fan) := loss (P.value X) (X p)

def Predictor.test (P : Predictor p) (β t : ℝ) (X : Fan) := bump β t (P.value X) (X p)

lemma Predictor.error_cont (P : Predictor p) : Continuous P.error := by
  unfold error loss
  refine continuous_finsetSum _ fun j _ => ?_
  have h : Continuous (fun X : Fan => component (X p) j) :=
    (Plaquette.component_cont j).comp (continuous_apply p)
  exact (h.sub ((continuous_apply j).comp P.cont)).pow 2

lemma Predictor.continuous (P : Predictor p) (β t : ℝ) : Continuous (P.test β t) :=
  (gate_cont.comp (continuous_apply p)).mul
    (continuous_const.sub (continuous_const.mul P.error_cont)).rexp

lemma Predictor.nonnegative (P : Predictor p) (β t : ℝ) (X : Fan) : 0 ≤ P.test β t X :=
  bump_nn _ _ _ _

lemma Predictor.mass (P : Predictor p) (hb : 0 < β) (t : ℝ) (X : Fan) :
    average p (P.test β t) X ≤ Real.exp t ^ 3 * Gibbs.gaussian (width β t / 2) := by
  simp only [average,test,P.fixed,Function.update_self]
  exact bump_mass hb t _

lemma Predictor.cost (P : Predictor p) (β t : ℝ) (hx : chord (X p) ≤ 1/1000) :
    3*t - 4*width β t * P.error X ≤ Real.log (1 + P.test β t X) := by
  rw [test,bump,gate_one hx,one_mul]
  apply le_trans _ (Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_left zero_le_one))
  rw [Real.log_exp]
  exact le_rfl

end ChargeLimit.JointLaw
