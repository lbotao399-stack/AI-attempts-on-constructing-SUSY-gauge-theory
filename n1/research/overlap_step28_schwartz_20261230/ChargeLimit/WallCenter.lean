import ChargeLimit.WallSymmetry

/-! Exact coordinate centering by constant color conjugation, at every coupling. -/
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

open Laplace.Probe (turns)
open Brascamp.Mesh (domain density moment total)

lemma reflected_embed (a : Fin 3) (u : Flat N) :
    embed N (reflect N a u) = (turns N).act (some a) (embed N u) := by
  funext x
  change _ = Laplace.Probe.flip (some a) x.2 (embed N u x)
  by_cases hx : x.1 ∈ range (TreeHaar.reserved N)
  · rw [free _ _ hx,free _ _ hx]
    unfold Laplace.Probe.flip
    split <;> simp
  obtain ⟨i,rfl⟩ := FreeHessian.complete x hx
  rw [embedded,embedded,reflected]
  rfl

lemma barrier_invariant (a : Fin 3) (u : Flat N) :
    barrier (embed N (reflect N a u)) = barrier (embed N u) := by
  unfold barrier
  apply Finset.sum_congr rfl
  intro e _
  simp only [mid,embedded,reflected,Laplace.Probe.flip]
  split <;> simp

lemma invariant (β : ℝ) (a : Fin 3) (u : Flat N) :
    potential β (reflect N a u) = potential β u := by
  unfold potential energy
  rw [barrier_invariant,reflected_embed,Laplace.Probe.turn_field,Thermal.Model.action_rotate]

theorem centered (hr : 0 < r) (β : ℝ) (N : ℕ+) :
    Centered r (potential (N:=N) β) := by
  intro i
  obtain ⟨a,ha⟩ := exists_ne i.2
  let g := fun u : Flat N => density (potential β) u * u i
  have h (u : Flat N) : g (reflect N a u) = - g u := by
    simp [g,density,invariant,reflected,Laplace.Probe.flip,ha]
  have he := (preserves N a).setIntegral_preimage_emb
    (reflect N a).measurableEmbedding g (closedBall 0 r)
  rw [reflect_cube _ _ hr] at he
  simp only [h,integral_neg] at he
  have hh : (∫ x in closedBall 0 r, g x) = 0 := by linarith only [he]
  change (∫ x in domain _ r, g x) / _ = 0
  rw [setIntegral_congr_set (closed_ae hr),hh,zero_div]

end ChargeLimit.BoxLaw
