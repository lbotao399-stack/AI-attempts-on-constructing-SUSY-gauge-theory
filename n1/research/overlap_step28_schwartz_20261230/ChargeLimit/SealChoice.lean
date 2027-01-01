import ChargeLimit.SealSupport

/-! Choose all radii and a single admissible cutoff before choosing the period or inverse coupling. -/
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

structure Fit (η r : ℝ) where
  W : LocalHaar.Window
  pos : 0 < r
  twice : 2*r ≤ W.a
  scale : 0 < η
  core : 25*η ≤ W.d
  small : ∀ g : SU2, chord g ≤ 25*η → ‖Chart.Coordinates.log g‖ ≤ r/2

theorem fit (L : Bounds c) : ∃ r η : ℝ, r ≤ radius L ∧ Nonempty (Fit η r) := by
  obtain ⟨W⟩ := LocalHaar.uniform
  let r := min (radius L) (W.a/2)
  have hr : 0 < r := lt_min (radius_pos L) (half_pos W.pos)
  obtain ⟨P⟩ := Chart.Coordinates.patch (half_pos hr)
  let η := min W.d P.width / 32
  have hp := P.pos
  have hd := W.core
  have hη : 0 < η := by unfold η; positivity
  have hh : 25*η < min W.d P.width := by unfold η; linarith [lt_min hd hp]
  refine ⟨r,η,min_le_left _ _,⟨W,hr,?_,hη,(lt_min_iff.mp hh).1.le,?_⟩⟩
  · linarith only [show r ≤ W.a/2 from min_le_right _ _]
  exact fun g hg => (P.read g (hg.trans_lt (lt_min_iff.mp hh).2)).2.1

theorem choice (L : Bounds c) :
    ∃ r η : ℝ, ∃ c' : SU2 → ℝ, r ≤ radius L ∧ Nonempty (Fit η r) ∧ Profile η c' := by
  obtain ⟨r,η,hr,⟨J⟩⟩ := fit L
  obtain ⟨c',h⟩ := profile J.scale
  exact ⟨r,η,c',hr,⟨J⟩,h⟩

lemma Fit.localizes (J : Fit η r) (h : Profile η c) (hv : SmallLinks η V)
    (hi : Laplace.integrand β c V G ≠ 0) : G ∈ closedBall (1:Links (Free N)) J.W.d := by
  refine mem_closedBall.mpr ((dist_pi_le_iff J.W.core.le).mpr fun e => ?_)
  change dist (G e).val (1:Force.Two) ≤ _
  rw [dist_eq_norm]
  exact (h.integrand J.scale hv hi e).trans J.core

lemma Fit.reads (J : Fit η r) (h : Profile η c) (hv : SmallLinks η V)
    (hi : Laplace.integrand β c V G ≠ 0) : ‖LocalHaar.get G‖ ≤ r/2 :=
  (pi_norm_le_iff_of_nonneg (half_pos J.pos).le).mpr
    fun e => J.small _ (h.integrand J.scale hv hi e)

end ChargeLimit.BoxLaw
