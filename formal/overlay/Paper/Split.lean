import Paper.Average

/-! # Products of two Grassmann integrals in different dimensions

The basis on the direct sum need not be ordered in blocks. Scaling
one block at a time determines the product functional up to a constant.
The reference Gaussian fixes that constant once and for all. -/

namespace Paper.Split
open Matrix
noncomputable section
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Projection onto the fine coordinates. -/
def left : Matrix n (n ⊕ m) ℂ := fromCols 1 0
/-- Projection onto the output coordinates. -/
def right : Matrix m (n ⊕ m) ℂ := fromCols 0 1

private lemma scalar (f : Grass n →ₗ[ℂ] ℂ)
    (h : ∀ (R : Matrix n n ℂ) (O : Grass n), f (subst R O)=det R*f O)
    (x X : Grass n) : f x * berezinOn X=f X * berezinOn x := by
  have w : weightOf f=body (weightOf f) • 1 := by
    refine scale_constant fun t ht => weight_scaled ?_ (h _)
    rw [det_smul,det_one,mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ ht)
  rw [weightOf_spec f x,weightOf_spec f X,w,smul_mul_assoc,one_mul,smul_mul_assoc,one_mul,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_right_comm]

set_option maxHeartbeats 750000 in
lemma product (x X : Grass n) (y Y : Grass m) :
    berezinOn (subst left x * subst right y) * (berezinOn X * berezinOn Y) =
    berezinOn (subst left X * subst right Y) * (berezinOn x * berezinOn y) := by
  let f : Grass n →ₗ[ℂ] ℂ :=
    berezinOn ∘ₗ LinearMap.mulRight ℂ (subst (right (n:=n)) y) ∘ₗ (subst left).toLinearMap
  let g : Grass m →ₗ[ℂ] ℂ :=
    berezinOn ∘ₗ LinearMap.mulLeft ℂ (subst (left (m:=m)) X) ∘ₗ (subst right).toLinearMap
  have a (R : Matrix n n ℂ) (O : Grass n) : f (subst R O) = det R*f O := by
    have h := berezin_subst (fromBlocks R 0 0 (1 : Matrix m m ℂ)) (subst left O * subst right y)
    rw [det_fromBlocks_zero₂₁,det_one,mul_one,map_mul,subst_comp,subst_comp] at h
    simp only [f,LinearMap.comp_apply,LinearMap.mulRight_apply,AlgHom.toLinearMap_apply]
    rw [subst_comp]
    simpa [left,right,fromCols_mul_fromBlocks,mul_fromCols] using h
  have b (R : Matrix m m ℂ) (O : Grass m) : g (subst R O) = det R*g O := by
    have h := berezin_subst (fromBlocks (1 : Matrix n n ℂ) 0 0 R) (subst left X * subst right O)
    rw [det_fromBlocks_zero₂₁,det_one,one_mul,map_mul,subst_comp,subst_comp] at h
    simp only [g,LinearMap.comp_apply,LinearMap.mulLeft_apply,AlgHom.toLinearMap_apply]
    rw [subst_comp]
    simpa [left,right,fromCols_mul_fromBlocks,mul_fromCols] using h
  calc
    _ = (f x * berezinOn X) * berezinOn Y := (mul_assoc _ _ _).symm
    _ = (g y * berezinOn Y) * berezinOn x := by
      rw [scalar f a x X,mul_right_comm]; rfl
    _ = _ := by rw [scalar g b y Y,mul_assoc,mul_comm (berezinOn y)]; rfl

lemma blocks (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    gaussianOn (fromBlocks A 0 0 B)=subst left (gaussianOn A)*subst right (gaussianOn B) := by
  have a : (left (n:=n) (m:=m))ᵀ*A*(left (n:=n) (m:=m))=fromBlocks A 0 0 (0 : Matrix m m ℂ) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [left,Matrix.mul_apply,fromCols,Matrix.one_apply]
  have b : (right (n:=n) (m:=m))ᵀ*B*(right (n:=n) (m:=m))=fromBlocks (0 : Matrix n n ℂ) 0 0 B := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [right,Matrix.mul_apply,fromCols,Matrix.one_apply]
  have s : fromBlocks A 0 0 B=fromBlocks A 0 0 (0 : Matrix m m ℂ)+fromBlocks (0 : Matrix n n ℂ) 0 0 B := by
    rw [fromBlocks_add]; simp
  change grassExp (form _)=subst left (grassExp (form A))*subst right (grassExp (form B))
  rw [exp_subst _ (form_body A),exp_subst _ (form_body B),subst_form,subst_form,a,b,s,form_add,
    exp_add (form_even _) (form_even _) (form_body _) (form_body _)]

/-- Reference-normalized Fubini, even if one of the integrals is zero. -/
theorem relative (C : Matrix n n ℂ) (F : Matrix m m ℂ)
    (u : IsUnit C.det) (a : Cᵀ= -C) (v : IsUnit F.det) (b : Fᵀ= -F)
    (x : Grass n) (y : Grass m) :
    berezinOn (subst left x * subst right y) / berezinOn (gaussianOn (fromBlocks C 0 0 F)) =
      (berezinOn x / berezinOn (gaussianOn C))*(berezinOn y / berezinOn (gaussianOn F)) := by
  have d : IsUnit (fromBlocks C 0 0 F).det := by rw [det_fromBlocks_zero₂₁]; exact u.mul v
  have t : (fromBlocks C 0 0 F)ᵀ= -(fromBlocks C 0 0 F) := by rw [fromBlocks_transpose,a,b,fromBlocks_neg]; simp
  rw [div_mul_div_comm,div_eq_div_iff (gaussian_both d t).2
    (mul_ne_zero (gaussian_both u a).2 (gaussian_both v b).2),blocks,mul_comm (berezinOn x*berezinOn y)]
  exact product _ _ _ _

/-- A shear of the fine variables leaves the output observable unchanged. -/
theorem shear {M : Matrix (n ⊕ m) (n ⊕ m) ℂ} {A : Matrix n n ℂ} {B : Matrix m m ℂ}
    (X : Matrix n m ℂ)
    (h : (fromBlocks 1 X 0 1)ᵀ*M*fromBlocks 1 X 0 1 = fromBlocks A 0 0 B)
    (O : Grass m) :
    berezinOn (gaussianOn M * subst right O) =
    berezinOn (subst left (gaussianOn A) * subst right (gaussianOn B * O)) := by
  have d : det (fromBlocks 1 X 0 1) = 1 := by simp
  have e : (right (n:=n) (m:=m))*fromBlocks (1 : Matrix n n ℂ) X 0 (1 : Matrix m m ℂ)=right := by
    unfold right
    erw [fromCols_mul_fromBlocks]
    simp
  rw [← berezin_change h d,subst_comp]
  erw [e]
  rw [blocks,mul_assoc,← map_mul]

end
end Paper.Split
