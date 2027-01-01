import ChargeLimit.MarginBox

/-! The derivative of the translated integral is the Bochner integral of the full ambient derivative. -/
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
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)
open FreeHessian (stars)
open Brascamp.Mesh (partialAt)
variable {d e : Coarse N}
open Brascamp.Mesh (domain density total moment)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Chart.Field N → E} {n : WithTop ℕ∞}

lemma Valid.bound (h : Valid r 0 g X) :
    ∃ s ∈ 𝓝 X, ∃ C : ℝ, ∀ Y ∈ s, ∀ u ∈ closedBall 0 r, ‖g (Y + embed N u)‖ ≤ C := by
  obtain ⟨a,ha,he⟩ := nhds_basis_closedBall.mem_iff.mp (h.nearby (by simp))
  let K := closedBall X a ×ˢ closedBall (0 : Flat N) r
  have hh : ContinuousOn (fun z => g (z.1 + embed N z.2)) K := by
    refine continuousOn_of_forall_continuousAt ?_
    rintro ⟨Y,u⟩ ⟨hy,hu⟩
    exact (he hy u hu).continuousAt.comp (f:=fun z : Chart.Field N × Flat N => z.1 + embed N z.2)
      (continuousAt_fst.add ((embed N).continuous.continuousAt.comp continuousAt_snd))
  obtain ⟨C,hC⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hh
  exact ⟨_,closedBall_mem_nhds X ha,C,fun Y hy u hu => hC (Y,u) ⟨hy,hu⟩⟩

lemma ae_inside (N : ℕ+) (hr : 0 < r) :
    ∀ᵐ u ∂volume.restrict (domain (I N) r), u ∈ closedBall 0 r :=
  (ae_restrict_mem (Brascamp.Mesh.measurable_domain _ _)).mono fun _ hu => Brascamp.Mesh.radius hr hu

lemma Valid.cont (h : Valid r 0 g X) (hr : 0 < r) : ContinuousAt (slice r g) X := by
  obtain ⟨s,hs,C,hC⟩ := h.bound
  refine continuousAt_of_dominated (F:=fun Z u => g (Z + embed N u)) (bound:=fun _ => C)
    (μ:=volume.restrict (domain (I N) r))
    ((h.nearby (by simp)).mono fun _ ht => (ht.integrable hr).aestronglyMeasurable)
    ?_ (integrableOn_const (Brascamp.Mesh.finite_domain _ hr)) ?_
  · exact Eventually.mono hs fun Z hz => (ae_inside N hr).mono fun u hu => hC Z hz u hu
  exact (ae_inside N hr).mono fun u hu => (h _ hu).continuousAt.comp (f:=fun Y => Y + embed N u)
    (continuousAt_id.add continuousAt_const)

lemma Valid.derivative (h : Valid r 1 g X) (hr : 0 < r) :
    HasFDerivAt (slice r g) (slice r (fderiv ℝ g) X) X := by
  have hd := h.derive (m:=0) (by norm_num)
  obtain ⟨s,hs,C,hC⟩ := hd.bound
  have he := h.nearby (by simp)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜:=ℝ)
    (F:=fun Z u => g (Z + embed N u)) (F':=fun Z u => fderiv ℝ g (Z + embed N u))
    (μ:=volume.restrict (domain (I N) r)) (bound:=fun _ => C) (inter_mem hs he)
    (he.mono fun _ ht => (ht.integrable hr).aestronglyMeasurable)
    (h.integrable hr) (hd.integrable hr).aestronglyMeasurable ?_
    (integrableOn_const (Brascamp.Mesh.finite_domain _ hr)) ?_
  · exact (ae_inside N hr).mono fun u hu Y hy => hC Y hy.1 u hu
  refine (ae_inside N hr).mono fun u hu Y hy => ?_
  have hh := ((show Valid r 1 g Y from hy.2) u hu).differentiableAt one_ne_zero
  simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using!
    hh.hasFDerivAt.comp Y ((hasFDerivAt_id Y).add_const (embed N u))

end ChargeLimit.BoxLaw
