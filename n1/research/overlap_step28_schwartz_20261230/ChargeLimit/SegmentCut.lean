import ChargeLimit.FourthResidual
import ChargeLimit.FourthRules

/-! Uniform four-jet estimates for the true product cutoff on translated sections. -/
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

lemma cutoff_all (hc : IsCutoff c) (N : ℕ+) : ContDiff ℝ ∞ (cutoff (N:=N) c) :=
  contDiff_prod (f:=piece c) (t:=faces N) fun p _ => (single_smooth hc).comp (readL p).toContinuousLinearMap.contDiff

structure CutBound (c : SU2 → ℝ) (M : ℝ) : Prop where
  one : 1 ≤ M
  through : ∀ {N : ℕ+} {u : Flat N} {X : Chart.Field N}, ‖X‖ ≤ 1 → ‖u‖ ≤ 1 →
    Through 4 (fun Y => cutoff c (Y+embed N u)) X 1 (M * area N^2)

lemma CutBound.pos (h : CutBound c M) : 0 < M := zero_lt_one.trans_le h.one

theorem Profile.four (h : Profile η c) : ∃ M : ℝ, CutBound c M := by
  obtain ⟨B,hB,hb⟩ := translate_bound 4 (single_smooth h.valid)
  refine ⟨270*B,by linarith,?_⟩
  intro N u X hx hu
  let g (p : Face N) (Y : Chart.Field N) := single c (read p Y + visible p u)
  have hg (p : Face N) : Through 4 (g p) X 1 B := by
    refine read_through (X:=X) (g:=fun z => single c (z+visible p u)) p ?_
    have hv : ‖visible p u‖ ≤ 1 :=
      (Chart.read_le p (embed N u)).trans ((embed_norm u).trans hu)
    refine (hb (read p X) ((Chart.read_le p X).trans hx) (visible p u) hv).rescale ?_ hB (by rw [one_mul])
    rw [single,abs_of_nonneg (h.valid.nonneg _)]
    exact h.cap _
  have hs := Through.prod (faces N) (u:=g) (w:=fun _ => 1) fun p _ => hg p
  rw [Finset.prod_const_one] at hs
  have he : (fun Y => cutoff c (Y+embed N u)) = (fun Y => ∏ p ∈ faces N, g p Y) := by
    funext Y
    unfold cutoff
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Chart.loop_eq]
    exact congrArg (fun z => c (Chart.loop z)) (show read p (Y + embed N u) = read p Y + visible p u from rfl)
  rw [he]
  refine hs.mono le_rfl ((mul_le_mul_of_nonneg_right (bulk_faces N)
    (zero_le_one.trans hB)).trans_eq ?_)
  rw [bulk,area_sq]
  ring

lemma unit_ray (hy : ‖Y‖ ≤ 1) (t : ℝ) : ‖t • Y‖ ≤ |t| := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hy

end ChargeLimit.BoxLaw
