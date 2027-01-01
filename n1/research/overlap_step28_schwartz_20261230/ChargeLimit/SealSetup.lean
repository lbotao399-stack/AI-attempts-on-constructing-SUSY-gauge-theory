import ChargeLimit.SealFrechet

/-! One admissible physical cutoff, chosen before all volumes and couplings, with a common comparison cube. -/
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

structure Setup (c : SU2 → ℝ) where
  auxiliary : SU2 → ℝ
  L : Bounds auxiliary
  r : ℝ
  η : ℝ
  a : ℝ
  pos : 0 < a
  plateau : Plateau a c
  within : r ≤ radius L
  fit : Fit η r
  profile : Profile η c

theorem setup : ∃ c : SU2 → ℝ, IsCutoff c ∧ Nonempty (Setup c) := by
  obtain ⟨c₀,h₀⟩ := profile one_pos
  obtain ⟨L⟩ := Chart.bounds h₀.valid
  obtain ⟨r,η,c,hr,⟨J⟩,h⟩ := choice L
  obtain ⟨a,ha,hp⟩ := h.interior
  exact ⟨c,h.valid,⟨c₀,L,r,η,a,ha,hp,hr,J,h⟩⟩

namespace Setup

variable (T : Setup c)

lemma region (hb : 1 ≤ β) : Region T.L T.r β := ⟨T.fit.pos,T.within,hb⟩

include T in
theorem diagonal (hb : 0 < β) (A : Tree.Links N) :
    actual β c N A A / 2 = Fluctuation.shift β c (Tree.lift A) A := by
  rw [T.fit.frechet T.profile]
  exact T.fit.diagonal T.profile hb A

include T in
theorem symmetric (β : ℝ) (A B : Tree.Links N) :
    actual β c N A B = actual β c N B A := by
  rw [T.fit.frechet T.profile]
  exact T.fit.symmetric T.profile β A B

end Setup

end ChargeLimit.BoxLaw
