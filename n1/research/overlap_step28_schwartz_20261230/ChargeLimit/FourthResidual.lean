import ChargeLimit.FourthLocal

/-! Exact cancellation of both the classical action and the entire linear part in a translated Wilson section. -/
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

def remainderCell (y x : Box) := cell (x+y) - cell x - fderiv ℝ cell x y

def excess (u : Flat N) (X : Chart.Field N) :=
  wilson (X + embed N u) - wilson X - fderiv ℝ wilson X (embed N u)

lemma excess_smooth (u : Flat N) : ContDiff ℝ ∞ (excess u) := by
  have h := smooth_wilson N
  exact ((h.comp (contDiff_id.add contDiff_const)).sub h).sub
    ((diff h).clm_apply contDiff_const)

lemma excess_eq (u : Flat N) (X : Chart.Field N) :
    excess u X = ∑ f ∈ faces N, remainderCell (visible f u) (read f X) := by
  unfold excess
  rw [decompose,decompose,wilson_first,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  rfl

lemma remainder_eq (x y : Box) :
    residual (fun p : Box × Box => cell (p.1+p.2)) (x,y) = remainderCell y x := by
  have hs : HasFDerivAt (fun p : Box × Box => p.1+p.2)
      (ContinuousLinearMap.fst ℝ Box Box + ContinuousLinearMap.snd ℝ Box Box) (x,0) :=
    hasFDerivAt_fst.add hasFDerivAt_snd
  have h := (Laplace.Probe.D smooth_cell _).comp (x,(0:Box)) hs
  simp only [Function.comp_def] at h
  unfold Laplace.Probe.residual remainderCell
  rw [h.fderiv]
  simp

lemma read_through {g : Box → ℝ} (p : Face N) (h : Through m g (read p X) M a) :
    Through m (fun Z => g (read p Z)) X M a := by
  let U : Chart.Field N →L[ℝ] Box := (readL p).toContinuousLinearMap
  have he (Y : Chart.Field N) : read p Y = U Y := rfl
  rw [he] at h
  exact Through.read (T:=U) (x:=X) (g:=g) (A:=M) (K:=a) (Laplace.Probe.read_small p) h

lemma visible_sum (u : Flat N) :
    (∑ f ∈ faces N, ‖visible f u‖^2) ≤ 6 * ∑ i, u i ^ 2 := by
  simpa only [visible_apply,Chart.here_norm,embed_sq] using Chart.incidence (embed N u)

theorem excess_bound (m : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {N : ℕ+} {u : Flat N} {X : Chart.Field N},
      ‖X‖ ≤ 1 → ‖u‖ ≤ 1 → Through m (excess u) X (M * ∑ i, u i ^ 2) 1 := by
  obtain ⟨C,hC,hh⟩ := localEnergy (m:=m)
    (g:=fun p : Box × Box => cell (p.1+p.2)) (smooth_cell.comp (contDiff_fst.add contDiff_snd))
  refine ⟨C*6,by linarith,?_⟩
  intro N u X hx hu
  have hg (p : Face N) : Through m (remainderCell (visible p u)) (read p X)
      (C * ‖visible p u‖^2) 1 := by
    have hv : ‖visible p u‖ ≤ 4 := (Chart.read_le p (embed N u)).trans
      ((embed_norm u).trans (hu.trans (by norm_num)))
    have hh' := hh _ ((Chart.read_le p X).trans hx) _ hv
    simp only [remainder_eq] at hh'
    exact hh'
  rw [funext (excess_eq u)]
  refine (Through.sum (faces N) (u:=fun p Z => remainderCell (visible p u) (read p Z))
    (w:=fun p => C * ‖visible p u‖^2) (fun p _ => read_through (X:=X) (g:=remainderCell (visible p u)) p (hg p))).mono ?_ le_rfl
  rw [← Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (visible_sum u) (zero_le_one.trans hC)

end ChargeLimit.BoxLaw
