import ChargeLimit.MarginDerivative

/-! Regularity of all finite orders and exact differentiation in two independent directions. -/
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

lemma Valid.smooth (k : ℕ) (h : Valid r k g X) (hr : 0 < r) : ContDiffAt ℝ k (slice r g) X := by
  induction k generalizing E with
  | zero =>
    simp only [Nat.cast_zero] at h ⊢
    exact contDiffAt_zero.mpr ⟨_,h.nearby (by simp),fun _ ht =>
      (Valid.cont ht hr).continuousWithinAt⟩
  | succ k ih =>
    rw [Nat.cast_succ] at h ⊢
    refine contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨slice r (fderiv ℝ g),?_,ih (h.derive le_rfl)⟩
    have hd := (h.reduce (m:=1) (by simp)).nearby (by simp)
    exact ⟨_,hd,fun _ ht => Valid.derivative ht hr⟩

variable {P : Chart.Field N → ℝ}

theorem Valid.first (h : Valid r 2 P X) (hr : 0 < r) (Y : Chart.Field N) :
    fderiv ℝ (slice r P) X Y =
      ∫ u in domain (I N) r, fderiv ℝ P (X + embed N u) Y := by
  rw [((h.reduce (m:=1) (by norm_num)).derivative hr).fderiv]
  exact ContinuousLinearMap.integral_apply ((h.derive (m:=1) (by norm_num)).integrable hr) _

theorem Valid.second (h : Valid r 2 P X) (hr : 0 < r) (Y Z : Chart.Field N) :
    hessian (slice r P) X Y Z =
      ∫ u in domain (I N) r, hessian P (X + embed N u) Y Z := by
  have hd := h.derive (m:=1) (by norm_num)
  have he : fderiv ℝ (slice r P) =ᶠ[𝓝 X] slice r (fderiv ℝ P) :=
    ((h.reduce (m:=1) (by norm_num)).nearby (by simp)).mono fun _ ht =>
      (ht.derivative hr).fderiv
  have hi := (hd.derive (m:=0) (by norm_num)).integrable hr
  rw [hessian,he.fderiv_eq,(hd.derivative hr).fderiv,slice,
    ContinuousLinearMap.integral_apply hi]
  exact ContinuousLinearMap.integral_apply (hi.apply_continuousLinearMap Y) _

end ChargeLimit.BoxLaw
