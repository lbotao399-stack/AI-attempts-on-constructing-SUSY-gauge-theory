import ChargeLimit.WallCenter

/-! Moment, weighted covariance and actual tail estimates for the physical reference integral. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}

structure Region (L : Bounds c) (r β : ℝ) : Prop where
  pos : 0 < r
  within : r ≤ radius L
  cold : 1 ≤ β

def avg (r β : ℝ) (F : Flat N → ℝ) := mean r (potential β) F

lemma Region.beta (R : Region L r β) : 0 < β := lt_of_lt_of_le one_pos R.cold

lemma Region.law (R : Region L r β) (N : ℕ+) : Potential r (potential (N:=N) β) :=
  regular L R.within _

lemma Region.bound (R : Region L r β) (hu : u ∈ closedBall 0 r) :
    ‖embed N u‖ ≤ radius L := in_cube R.within hu

theorem Region.mixed (R : Region L r β) (hw : Slow (tolerance L) W)
    (hf : Smooth r F) (hg : Smooth r G) :
    2*(β/1024) * |covariance r (potential β) F G| ≤
      avg r β (Brascamp.Mesh.cost (metric W) F) + avg r β (Brascamp.Mesh.cost (metric W⁻¹) G) := by
  rw [← metric_inverse]
  exact (lower L R.within R.beta hw).covariance_bound R.pos hw.metric_pos
    (div_pos R.beta (by norm_num)) (R.law N) hf hg

theorem Region.square (R : Region L r β) (i : I N) :
    avg r β (fun u => u i ^ 2) ≤ 1024 / β := by
  refine ((gap L R.within R.beta N).square R.pos (div_pos R.beta (by norm_num))
    (R.law N) (centered R.pos _ _) i).trans_eq ?_
  ring

lemma count (N : ℕ+) : (Fintype.card (I N):ℝ) = 135 * N.val^4 := by
  change (Fintype.card (TreeHaar.Free N × Fin 3):ℝ) = _
  rw [Fintype.card_prod,TreeHaar.card_free,Fintype.card_fin]
  push_cast
  ring

def risk (N : ℕ+) (β a : ℝ) := 270 * N.val^4 * Real.exp (-(a^2/2048)*β)

lemma risk_eq (N : ℕ+) (β a : ℝ) :
    2 * Fintype.card (I N) * Real.exp (-(β/1024)*a^2/2) = risk N β a := by
  rw [risk,count,show -(β/1024)*a^2/2 = -(a^2/2048)*β by ring]
  ring

theorem Region.excursion (R : Region L r β) (ha : 0 < a)
    (hf : Regular r F) (hC : 0 ≤ C) (hb : ∀ u ∈ closedBall 0 r, |F u| ≤ C)
    (hz : ∀ u ∈ closedBall 0 r, ‖u‖ < a → F u = 0) :
    |avg r β F| ≤ C * risk N β a := by
  rw [← risk_eq]
  exact (gap L R.within R.beta N).excursion R.pos (div_pos R.beta (by norm_num))
    (R.law N) (centered R.pos _ _) ha (hf.weighted (R.law N) R.pos) hC hb hz

theorem Region.tail (R : Region L r β) (ha : 0 < a) (N : ℕ+) :
    avg r β ({u : Flat N | a ≤ ‖u‖}.indicator fun _ => 1) ≤ risk N β a := by
  rw [← risk_eq]
  exact (gap L R.within R.beta N).tail R.pos (div_pos R.beta (by norm_num))
    (R.law N) (centered R.pos _ _) ha

end ChargeLimit.BoxLaw
