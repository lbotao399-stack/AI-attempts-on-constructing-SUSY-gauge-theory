import Paper.Step24

/-! # Right Grassmann derivatives characterize the Berezin functional -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma right_top (f : Grass n →ₗ[ℂ] ℂ)
    (h : ∀ p x, f (deriv p x) = 0) (x : Grass n) (s : Finset n) :
    ∃ y : Grass n, f y = f x ∧ berezinOn y = berezinOn x ∧ ∀ p ∈ s, y * gen p = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x,rfl,rfl,by simp⟩
  | @insert p s hp ih =>
    obtain ⟨y,d,t,z⟩ := ih
    refine ⟨y - subst (Paper.drop p) y,?_,?_,?_⟩
    · have e := h p (y*gen p)
      rw [deriv_gen,if_pos rfl,← drop_spec] at e
      rw [map_sub,e,sub_zero,d]
    · have e := berezin_deriv p (y*gen p)
      rw [deriv_gen,if_pos rfl,← drop_spec] at e
      rw [map_sub,e,sub_zero,t]
    intro i hi
    rcases mem_insert.mp hi with rfl | w
    · rw [drop_spec,sub_sub_cancel,mul_assoc,gen_sq,mul_zero]
    have e := congrArg (subst (Paper.drop p)) (z i w)
    rw [map_mul,drop_gen,if_neg (show i ≠ p from fun q => hp (q ▸ w)),map_zero] at e
    rw [sub_mul,e,z i w,sub_zero]

lemma proportional (f : Grass n →ₗ[ℂ] ℂ) (h : ∀ p x, f (deriv p x) = 0) (x : Grass n) :
    f x = berezinOn x * f Paper.top := by
  obtain ⟨y,d,t,z⟩ := right_top f h x univ
  obtain ⟨w,r⟩ := word_of_killed (List.nodup_ofFn.mpr (Fintype.equivFin n).symm.injective)
    (fun i _ => z i (mem_univ _))
  change y = w * Paper.top at r
  rw [← d,← t,r,kill_top,map_smul,map_smul,berezin_top,smul_eq_mul,smul_eq_mul,mul_one]

end Paper.CutComparison
end

/-! ## The Schwinger–Dyson equations fix every moment up to the top coefficient -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma gaussian_inverse (M : Matrix n n ℂ) : gaussianOn M * gaussianOn (-M) = 1 := by
  change grassExp (form M) * grassExp (form (-M)) = _
  rw [← exp_add (form_even _) (form_even _) (form_body _) (form_body _),
    ← form_add,add_neg_cancel]
  rw [grassExp,Finset.sum_range_succ']
  simp [form,pow_succ]

lemma gaussian_top (M : Matrix n n ℂ) : Paper.top * gaussianOn M = Paper.top := by
  rw [top_kill]
  change body (gaussianOn M) • Paper.top = _
  rw [gaussianOn,sum_range_succ',map_add,map_sum]
  simp [form_body,pow_succ]

lemma slope_minus {M : Matrix n n ℂ} (g : Mᵀ = -M) (i : n) :
    slopeForm (-M) i = ∑ j, M i j • gen j := by
  rw [slopeForm,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : M j i = -M i j := congrFun (congrFun g i) j
  rw [neg_apply,neg_apply,e,smul_smul]
  congr 1
  ring

theorem gaussian_unique (f : Grass n →ₗ[ℂ] ℂ) {M : Matrix n n ℂ} (g : Mᵀ = -M)
    (h : ∀ i x, f (deriv i x) = ∑ j, M i j * f (x * gen j)) (x : Grass n) :
    f x = berezinOn (gaussianOn M * x) * f Paper.top := by
  let F := f.comp (LinearMap.mulRight ℂ (gaussianOn (-M)))
  have a : ∀ i y, F (deriv i y) = 0 := by
    intro i y
    have b := h i (y * gaussianOn (-M))
    rw [passes_gaussian _ _,deriv_gaussian,slope_minus g,← mul_assoc,map_add] at b
    simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul] at b
    exact add_left_cancel (b.trans (add_zero _).symm)
  have c := proportional F a (gaussianOn M * x)
  change f (gaussianOn M * x * gaussianOn (-M)) =
    _ * f (Paper.top * gaussianOn (-M)) at c
  have d : x * gaussianOn M = gaussianOn M * x :=
    Subalgebra.mem_center_iff.mp (exp_central (form_even M)) _
  rw [← d,mul_assoc,gaussian_inverse,mul_one,d,gaussian_top] at c
  exact c

end Paper.CutComparison
end

/-! ## Right differentiation through the change of one-particle basis -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {l : Type*} [Fintype l] [DecidableEq l]

lemma chain_right (R : Matrix n l ℂ) (i : l) (x : Grass n) :
    deriv i (subst R x) = ∑ j, R j i • subst R (deriv j x) := by
  induction x using grass_induction with
  | one => simp [deriv_one]
  | add _ _ hx hy => simp only [map_add,hx,hy,smul_add,sum_add_distrib]
  | smul c _ hx =>
    simp only [map_smul,hx,Finset.smul_sum]
    exact sum_congr rfl fun j _ => smul_comm ..
  | mul x p hx =>
    rw [map_mul,subst_gen,mul_sum,map_sum]
    simp only [mul_smul_comm,map_smul,deriv_gen,map_sub,map_mul,apply_ite (subst R),map_zero,smul_sub,
      sum_sub_distrib,smul_ite,smul_zero,hx]
    simp only [sum_ite_eq,sum_ite_eq',mem_univ,if_true]
    congr 1
    rw [subst_gen]
    simp only [Finset.sum_mul,smul_mul_assoc,Finset.mul_sum,mul_smul_comm,Finset.smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm ..

lemma chain_back (R : Matrix n l ℂ) (W : Matrix l n ℂ)
    (a : R * W = 1) (b : W * R = 1) (i : n) (x : Grass n) :
    subst R (deriv i x) = ∑ j, W j i • deriv j (subst R x) := by
  have h := congrArg (subst R) (chain_right W i (subst R x))
  simpa only [subst_comp,a,b,subst_one,map_sum,map_smul] using h

lemma subst_top (R : Matrix n l ℂ) (W : Matrix l n ℂ) (b : W * R = 1) :
    subst R Paper.top = berezinOn (subst R Paper.top) • Paper.top := by
  have z (p : l) : subst R Paper.top * gen p = 0 := by
    have e := congrArg (subst R) (top_kill (subst W (gen p)))
    rw [map_mul,subst_comp,b,subst_one] at e
    change _ = subst R (body (subst W (gen p)) • Paper.top) at e
    rw [body_subst,body_gen,zero_smul,map_zero] at e
    exact e
  obtain ⟨w,d⟩ := word_of_killed (List.nodup_ofFn.mpr (Fintype.equivFin l).symm.injective)
    (fun p _ => z p)
  change subst R Paper.top = w * Paper.top at d
  rw [d,kill_top,map_smul,berezin_top,smul_eq_mul,mul_one]

end Paper.CutComparison
end

/-! ## Covariance of the finite source equations under a rectangular change of basis -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {l : Type*} [Fintype l] [DecidableEq l]
variable (R : Matrix n l ℂ) (W : Matrix l n ℂ)
    (a : R * W = 1) (b : W * R = 1) (f : Grass l →ₗ[ℂ] ℂ)

include b in
lemma source_row (x : Grass n) :
    (fun j => f (subst R x * gen j)) =
      W *ᵥ (fun i => f (subst R (x * gen i))) := by
  funext j
  have e := subst_comp W R (gen j)
  rw [b,subst_one] at e
  conv_lhs => rw [← e,← map_mul,subst_gen]
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,mulVec,dotProduct]

include a b

theorem change_source {M : Matrix l l ℂ}
    (h : ∀ i x, f (deriv i x) = ∑ j, M i j * f (x * gen j))
    (i : n) (x : Grass n) :
    f (subst R (deriv i x)) = ∑ j, (Wᵀ * M * W) i j * f (subst R (x * gen j)) := by
  rw [chain_back R W a b,map_sum]
  simp only [map_smul,smul_eq_mul,h]
  change (Wᵀ *ᵥ (M *ᵥ (fun j => f (subst R x * gen j)))) i =
    ((Wᵀ * M * W) *ᵥ (fun j => f (subst R (x * gen j)))) i
  rw [source_row R W b f,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc]

theorem change_gaussian {M : Matrix l l ℂ} {K : Matrix n n ℂ}
    (h : ∀ i x, f (deriv i x) = ∑ j, M i j * f (x * gen j))
    (k : Wᵀ * M * W = K) (g : Kᵀ = -K) (x : Grass n) :
    f (subst R x) = berezinOn (gaussianOn K * x) * f (subst R Paper.top) := by
  refine gaussian_unique (f.comp (subst R).toLinearMap) g ?_ x
  intro i y
  rw [← k]
  exact change_source R W a b f h i y

end Paper.CutComparison
end
