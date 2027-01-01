import ChargeLimit.BrickRate

/-! Summability of products of responses on all faces and on the Haar coordinates. -/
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

def tagged (N : ℕ+) : Face N ↪ Index N × Fin 4 where
  toFun f := (anchor f,f.2.2)
  inj' := by
    rintro ⟨x,i,j⟩ ⟨y,k,l⟩ h
    change ((((x,i),0),j) : Index N × Fin 4) = (((y,k),0),l) at h
    simpa only [Prod.mk.injEq,and_true,and_assoc] using h

lemma anchors {g : Index N → ℝ} (hg : ∀ i, 0 ≤ g i) :
    ∑ f ∈ faces N, g (anchor f) ≤ 4 * ∑ i, g i := by
  have ha : ∑ f, g ((tagged N f).1) ≤ ∑ j : Index N × Fin 4, g j.1 := by
    rw [← Finset.sum_map (f:=fun z : Index N × Fin 4 => g z.1)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hg _
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
    hg _).trans
  refine ha.trans_eq ?_
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  simp

lemma Rate.faces (h : Rate L p q) (g : Core q K) (hx : Damped q K x X) (hy : Damped q K y Y) :
    ∑ f ∈ Force.faces N, ‖read f X‖ * ‖read f Y‖ ≤
      (K/q)^2 * p ^ steps x y * (4 * LocalResponse.total p 0) := by
  have hp := h.pos
  have hq := g.pos
  have hk := g.scale
  have ht : ∑ f ∈ Force.faces N, p ^ steps x (anchor f) ≤ 4 * LocalResponse.total p 0 :=
    (anchors (g:=fun z => p ^ steps x z) fun _ => by positivity).trans
      (mul_le_mul_of_nonneg_left (LocalResponse.row hp.le h.lt x (Function.Embedding.refl _))
        (by norm_num))
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  have hv : visits f (anchor f).1 := Chart.hit f 0
  have ha := hx.read hq g.lt hk.le (y:=anchor f) hv
  have hb := hy.read hq g.lt hk.le (y:=anchor f) hv
  refine (mul_le_mul ha hb (norm_nonneg _) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (h.join hq x y (anchor f)) (sq_nonneg (K/q))]

end ChargeLimit.BoxLaw
