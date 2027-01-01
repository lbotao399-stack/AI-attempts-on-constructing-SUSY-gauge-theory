import ChargeLimit.HaarBump

/-! A compact change of variables with the actual derivative of the translating map. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

namespace Regular.Core
variable {P : Regular E} (D : P.Core) {f : Links E → ℝ}

def kernel (x : Links E) (u : Space E) := jac x u * D.k (shift x u)

lemma kernel_cont (hx : x ∈ P.S) (hu : u ∈ P.U) :
    ContinuousAt (Function.uncurry D.kernel) (x,u) := by
  obtain ⟨_,ht,hj,_⟩ := P.transport x hx u hu
  exact hj.mul (D.cont.continuousAt.comp ht)

lemma change (hf : D.Local f) (hx : x ∈ P.S) :
    (∫ v, D.test f x v) = ∫ u in P.U, D.kernel x u * f (put u) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (s:=P.U) (f:=shift x) (f':=fderiv ℝ (shift x)) measurableSet_closedBall
    (fun u hu => (P.transport x hx u hu).1.hasFDerivAt.hasFDerivWithinAt) (P.injective hx)
    (D.test f x)
  have he : ∀ v ∉ shift x '' P.U, D.test f x v = 0 := by
    intro v hv
    exact by_contra fun hn => hv (D.inward hf hn).2
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he,h]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro u hu
  change jac x u * (D.k (shift x u) * f (x * put (shift x u))) = D.kernel x u * f (put u)
  rw [P.move x hx u hu,kernel,mul_assoc]

lemma test_int (hf : Continuous f) :
    Integrable (Function.uncurry (D.test f)) ((law E).prod volume) := by
  have h : Continuous (Function.uncurry (D.test f)) :=
    (D.cont.comp continuous_snd).mul
      (hf.comp (continuous_fst.mul ((put_cont E).comp continuous_snd)))
  apply h.integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ.prod (isCompact_closedBall (0:Space E) D.d)) ?_
  intro p hp
  exact ⟨mem_univ _,D.where_k (mul_ne_zero_iff.mp (show D.test f p.1 p.2 ≠ 0 from hp)).1⟩

end Regular.Core

end ChargeLimit.LocalHaar
