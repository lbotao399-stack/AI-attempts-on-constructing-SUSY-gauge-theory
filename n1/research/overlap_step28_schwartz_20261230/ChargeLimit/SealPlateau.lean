import ChargeLimit.MarginTheorem

/-! The admissible class in the target admits arbitrarily narrow, smooth trace plateaux. -/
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

structure Profile (η : ℝ) (c : SU2 → ℝ) : Prop where
  valid : IsCutoff c
  cap : ∀ g, c g ≤ 1
  flat : ∀ᶠ g in 𝓝 (1:SU2), c g = 1
  support : ∀ g, c g ≠ 0 → chord g ≤ η

lemma chord_sq (g : SU2) : chord g ^ 2 = 2 - Force.tr g := by
  rw [← Force.energy_eq,Force.energy]
  ring

theorem profile (hη : 0 < η) : ∃ c, Profile η c := by
  let d := min η (1/1000)
  have hd : 0 < d := lt_min hη (by norm_num)
  let b : ContDiffBump (2:ℝ) :=
    ⟨d^2/2,d^2,by positivity,half_lt_self (by positivity)⟩
  let c : SU2 → ℝ := fun g => b (Force.tr g)
  have hs (g) (hg : c g ≠ 0) : chord g ≤ d := by
    have he : Force.tr g ∈ Function.support b := hg
    rw [b.support_eq,mem_ball,Real.dist_eq] at he
    have hh : |Force.tr g - 2| < d^2 := he
    nlinarith only [chord_sq g,(abs_lt.mp hh).1,hd]
  have h2 : Force.tr 1 = 2 := by
    change (Matrix.trace (1 : Force.Two)).re = _
    rw [Matrix.trace_one]
    norm_num
  have hc : Continuous (fun g : SU2 => Force.tr g) := by unfold Force.tr; fun_prop
  have h1 : ∀ᶠ g in 𝓝 (1:SU2), c g = 1 := by
    have hm : closedBall (2:ℝ) b.rIn ∈ 𝓝 (Force.tr 1) := by
      rw [h2]
      exact closedBall_mem_nhds _ b.rIn_pos
    exact ((hc.tendsto 1).eventually hm).mono fun _ hh => b.one_of_mem_closedBall hh
  have hv : IsCutoff c :=
    ⟨⟨b,b.contDiff,fun _ => rfl⟩,fun _ => b.nonneg,
      zero_lt_one.trans_eq h1.self_of_nhds.symm,fun g hg => (hs g hg).trans (min_le_right _ _)⟩
  exact ⟨c,hv,fun _ => b.le_one,h1,fun g hg => (hs g hg).trans (min_le_left _ _)⟩

end ChargeLimit.BoxLaw
