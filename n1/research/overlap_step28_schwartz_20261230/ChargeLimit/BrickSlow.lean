import ChargeLimit.BrickRate

/-! Reciprocal two-center weights are admissible and keep the endpoint separation in each Dirichlet energy. -/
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

lemma Rate.ratio (h : Rate L p q) (x y : Index N) {a b : Index N} (he : Chart.Near 1 a b) :
    factor p x y a / factor p x y b ≤ 1 + tolerance L := by
  have hp := h.pos
  have eh := (LocalResponse.near b a).mono
    ((LocalResponse.comm b a).le.trans (LocalResponse.steps_le he))
  have ha := LocalResponse.neighbor (x:=y) hp h.lt he
  have hb := LocalResponse.neighbor (x:=x) hp h.lt eh
  refine le_trans ?_ h.small
  unfold factor
  have hm := mul_le_mul ha hb (by positivity) (by positivity)
  field_simp at hm ⊢
  linarith only [hm]

lemma Rate.slow (h : Rate L p q) (x y : Index N) : Slow (tolerance L) (factor p x y) := by
  have hp := h.pos
  refine ⟨factor_pos hp _ _,fun {a b} he => abs_le.mpr ⟨?_,by linarith [h.ratio x y he]⟩⟩
  have eh := (LocalResponse.near b a).mono
    ((LocalResponse.comm b a).le.trans (LocalResponse.steps_le he))
  have ha := factor_pos hp x y a
  have hb := factor_pos hp x y b
  have hd := (div_le_iff₀ ha).mp (h.ratio x y eh)
  have ht := tolerance_pos L
  rw [le_sub_iff_add_le,le_div_iff₀ hb]
  rcases le_total (factor p x y b) (factor p x y a) with hl|hl
  · linarith only [hl,mul_pos ht hb]
  linarith only [hd,mul_le_mul_of_nonneg_left hl ht.le]

lemma Rate.damp (h : Rate L p q) (hq : 0 < q) (x y z : Index N) :
    (factor p x y z)^2 * (q ^ steps x z)^2 ≤ (p ^ steps x y)^2 * q ^ steps x z := by
  have hp := h.pos
  rw [factor,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hd := LocalResponse.triangle x z y
  rw [LocalResponse.comm z y] at hd
  have hc : q ^ steps x z ≤ (p^4) ^ steps x z := pow_le_pow_left₀ hq.le h.compatible _
  calc
    _ ≤ (p ^ steps y z)^2 * ((p^4) ^ steps x z) * q ^ steps x z := by
      rw [sq (q ^ _),← mul_assoc]
      gcongr
    _ ≤ _ := by
      rw [mul_right_comm ((p ^ steps x y)^2),← pow_mul,← pow_mul,← pow_mul,← pow_mul,
        ← pow_add,← pow_add]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hp.le h.lt.le (by omega)) (by positivity)

end ChargeLimit.BoxLaw
