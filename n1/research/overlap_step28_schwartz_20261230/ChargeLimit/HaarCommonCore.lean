import ChargeLimit.HaarProduct
import ChargeLimit.HaarExact

/-! Pull the inner radius and support conditions from one link to a whole lattice. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

open scoped ContDiff

variable {g : SU2} {w z : Vec}

lemma transfer_core {P : Regular Unit} (D : P.Core)
    (Q : Regular E) (he : Q.a = P.a) : ∃ B : Q.Core, B.d = D.d := by
  have liftG {x : Links E} (hx : x ∈ closedBall 1 D.d) (i : E) :
      (fun _ : Unit => x i) ∈ closedBall (1:Links Unit) D.d :=
    combine_dist D.pos.le fun _ => component_dist hx i
  have liftV {u : Space E} (hu : u ∈ closedBall 0 D.d) (i : E) :
      (fun _ : Unit => u i) ∈ closedBall (0:Space Unit) D.d :=
    combine_dist D.pos.le fun _ => component_dist hu i
  refine ⟨⟨D.d,D.pos,D.le.trans_eq he.symm,fun y hy => ?_,fun y hy u hu => ?_⟩,rfl⟩
  · have h (i : E) := D.cover _ (liftG hy i)
    constructor
    · change get y ∈ closedBall 0 Q.a
      rw [he]
      exact combine_dist P.pos.le fun i => component_dist (h i).1 ()
    exact funext fun i => congrFun (h i).2 ()
  change _ ∈ closedBall (1:Links E) Q.a
  rw [he]
  exact combine_dist P.pos.le fun i => component_dist (D.restrict _ (liftG hy i) _ (liftV hu i)) ()

end ChargeLimit.LocalHaar
