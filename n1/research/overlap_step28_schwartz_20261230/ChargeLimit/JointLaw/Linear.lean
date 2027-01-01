import ChargeLimit.JointLaw.Prediction

/-! Eliminate one nonzero coefficient from an arbitrary affine color combination to obtain a five-plaquette predictor. -/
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
variable {w : Face → ℝ}

def combination (w : Face → ℝ) (X : Fan) (b : Fin 3) :=
  ∑ p, w p * component (X p) b

def residual (w : Face → ℝ) (v : Fin 3 → ℝ) (X : Fan) :=
  ∑ b, (combination w X b - v b)^2

lemma residual_nn (w : Face → ℝ) (v : Fin 3 → ℝ) (X : Fan) : 0 ≤ residual w v X :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma combination_cont (w : Face → ℝ) (b : Fin 3) :
    Continuous (fun X => combination w X b) := by
  refine continuous_finsetSum _ fun p _ => ?_
  have ht : Continuous (fun X : Fan => component (X p) b) :=
    (Plaquette.component_cont b).comp (continuous_apply p)
  exact continuous_const.mul ht

lemma residual_cont (w : Face → ℝ) (v : Fin 3 → ℝ) : Continuous (residual w v) :=
  continuous_finsetSum _ fun _ _ => ((combination_cont w _).sub continuous_const).pow 2

def linear (p : Face) (w : Face → ℝ) (v : Fin 3 → ℝ) : Predictor p where
  value X b := (v b - ∑ q ∈ Finset.univ.erase p, w q * component (X q) b) / w p
  cont := by
    apply continuous_pi
    intro b
    refine Continuous.div_const (continuous_const.sub (continuous_finsetSum _ fun q _ => ?_)) _
    have ht : Continuous (fun X : Fan => component (X q) b) :=
      (Plaquette.component_cont b).comp (continuous_apply q)
    exact continuous_const.mul ht
  fixed := by
    intro X g
    funext b
    congr 2
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hq).1]

lemma linear_sq (hw : w p ≠ 0) (v : Fin 3 → ℝ) (X : Fan) :
    w p ^ 2 * (linear p w v).error X = residual w v X := by
  rw [Predictor.error,loss,Finset.mul_sum,residual]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_pow,combination,← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  congr 1
  simp only [linear]
  field_simp
  ring

end ChargeLimit.JointLaw
