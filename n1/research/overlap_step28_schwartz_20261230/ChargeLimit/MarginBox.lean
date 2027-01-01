import ChargeLimit.StressCovariance

/-! Uniform regularity in a neighborhood of a compact translated cube. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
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
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)
open FreeHessian (stars)
open Brascamp.Mesh (partialAt)
variable {d e : Coarse N}
open Brascamp.Mesh (domain density total moment)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Chart.Field N → E} {n : WithTop ℕ∞}

def slice (r : ℝ) (g : Chart.Field N → E) (X : Chart.Field N) :=
  ∫ u in domain (I N) r, g (X + embed N u)

def Valid (r : ℝ) (n : WithTop ℕ∞) (g : Chart.Field N → E) (X : Chart.Field N) :=
  ∀ u ∈ closedBall 0 r, ContDiffAt ℝ n g (X + embed N u)

lemma Valid.nearby (h : Valid r n g X) (hn : n ≠ ∞) : ∀ᶠ Y in 𝓝 X, Valid r n g Y := by
  refine Brascamp.Mesh.uniform (isCompact_closedBall (0:Flat N) r) fun u hu => ?_
  have ht := (show Tendsto Prod.fst (𝓝 X ×ˢ 𝓝 u) (𝓝 X) from tendsto_fst).add
    (((embed N).continuous.tendsto u).comp tendsto_snd)
  exact ht.eventually ((h u hu).eventually hn)

lemma Valid.reduce (h : Valid r n g X) {m : WithTop ℕ∞} (hm : m ≤ n) : Valid r m g X :=
  fun u hu => (h u hu).of_le hm

lemma Valid.derive (h : Valid r n g X) {m : WithTop ℕ∞} (hm : m+1 ≤ n) :
    Valid r m (fderiv ℝ g) X := fun u hu => (h u hu).fderiv_right hm

lemma Valid.integrable (h : Valid r n g X) (hr : 0 < r) :
    IntegrableOn (fun u => g (X + embed N u)) (domain (I N) r) := by
  apply IntegrableOn.mono_set _ (Brascamp.Mesh.radius hr)
  exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) <|
    continuousOn_of_forall_continuousAt fun u hu =>
      (h u hu).continuousAt.comp (f:=fun v => X + embed N v)
        (continuousAt_const.add (embed N).continuous.continuousAt)

end ChargeLimit.BoxLaw
