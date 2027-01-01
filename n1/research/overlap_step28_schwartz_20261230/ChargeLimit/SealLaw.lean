import ChargeLimit.SealTranslate
import ChargeLimit.SealVolume

/-! Translate the true Haar marginal to any center inside the support collar. -/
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
open Force (chord)
open Haar (Links law Edge)
open TreeHaar (fill Free)
variable {U : GaugeField (N*2)} {V : GaugeField N} {A : Tree.Links N}
  {G : Links (Free N)} {η : ℝ}

def packed (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) (u : Flat N) :=
  LocalHaar.cosines (pack N u) * Laplace.integrand β c V (LocalHaar.put (pack N u))

theorem Fit.law (J : Fit η r) (h : Profile η c) (N : ℕ+) :
    ∃ D : ℝ, 0 < D ∧ ∀ (β : ℝ) (V : GaugeField N), SmallLinks η V →
      ∀ u : Flat N, ‖u‖ ≤ r/2 →
        Laplace.partition β c V = D * ∫ v in closedBall (0:Flat N) r, packed β c V (v+u) := by
  obtain ⟨D,hD,hinv,hm⟩ := J.W.law_on (Free N)
  refine ⟨D,hD,?_⟩
  intro β V hv u hu
  have he := hm 1 _ (Laplace.int_cont β h.valid V) fun y hy =>
    J.localizes h hv (β:=β) (G:=y) (by rwa [one_mul] at hy)
  simp only [one_mul] at he
  rw [Laplace.partition,he,← pack_integral]
  congr 1
  apply J.translate (g:=packed β c V) hu
  intro v hv' hi
  have hvv : pack N v ∈ closedBall 0 J.W.a := by
    simpa only [mem_closedBall,dist_zero_right,pack_norm] using! hv'
  have ht := J.reads h hv (β:=β) (G:=LocalHaar.put (pack N v)) (right_ne_zero_of_mul hi)
  rwa [hinv _ hvv,pack_norm] at ht

end ChargeLimit.BoxLaw
