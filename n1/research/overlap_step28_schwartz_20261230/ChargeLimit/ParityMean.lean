import ChargeLimit.FourthSpin

/-! An exact pointwise second-order mean-value formula along each ray of the Wilson action. -/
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
variable {c' : SU2 → ℝ} {T : Setup c'} {η : ℝ}
open Brascamp.Mesh (domain density total moment)
open Laplace.Probe (turns Spins)
variable {P Q : Chart.Field N → ℝ}
open Laplace.Probe (Jet)
variable {B D : ℝ}
open Brascamp.Mesh (measurable_domain mean_mono mean_scale mean_const)
open Laplace.Probe (residual residual_smooth residual_vanishes)
variable {m : ℕ}
open Chart (Fiber Free seed sq)
variable {A : Tree.Links N} {j₀ : Fin 3}

lemma second_scalar {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    ∃ z ∈ Ioo (0:ℝ) 1, g 1 - g 0 - _root_.deriv g 0 = iteratedDeriv 2 g z / 2 := by
  have hs : ContDiff ℝ ((1:ℕ) + 1 : ℕ∞ω) g := by norm_num; exact hg
  obtain ⟨z,hz,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=1)
    zero_ne_one hs.contDiffOn
  rw [uIoo_of_lt zero_lt_one] at hz
  refine ⟨z,hz,?_⟩
  have hu (n : ℕ) (hn : n ≤ 2) :
      iteratedDerivWithin n g (uIcc 0 1) 0 = iteratedDeriv n g 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
      (hg.of_le (by exact_mod_cast hn)).contDiffAt left_mem_uIcc
  rw [taylor_within_apply] at he
  simp only [Finset.sum_range_succ,hu 1 (by decide),hu 0 (by decide)] at he
  norm_num [Nat.factorial] at he
  linarith only [he]

lemma wilson_intermediate (X : Chart.Field N) :
    ∃ t ∈ Ioo (0:ℝ) 1, wilson X = hessian wilson (t • X) X X / 2 := by
  let g := fun s => wilson (line 0 X s)
  have hg : ContDiff ℝ 2 g := (contDiff_infty.mp (smooth_wilson N) 2).comp (Chart.smooth_line _ _)
  have hd : _root_.deriv g = fun t => fderiv ℝ wilson (line 0 X t) X :=
    funext fun t => (Chart.first (ordinary _)).deriv
  obtain ⟨t,ht,he⟩ := second_scalar hg
  have he' : iteratedDeriv 2 g t = hessian wilson (line 0 X t) X X := by
    change iteratedDeriv (1+1:ℕ) g t = _
    rw [iteratedDeriv_succ,iteratedDeriv_one,hd]
    exact (Chart.second (ordinary _) _).deriv
  simp only [he',hd,Chart.start,wilson_stationary,sub_zero] at he
  refine ⟨t,ht,?_⟩
  simpa only [g,line,zero_add,one_smul,zero_smul,wilson_cold,sub_zero] using he

end ChargeLimit.BoxLaw
