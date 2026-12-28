import Mathlib
namespace XuGap.ActualMagneticBlockFlatten
noncomputable section
open scoped BigOperators
variable {I J E:Type*} [Fintype I] [Fintype J] [NormedAddCommGroup E]

/-- Uniform block norm controls the genuine scalar matrix entry sum
with only the fixed spin/color cardinality. No lattice-volume factor. -/
theorem weighted_flatten_row (w:I→I→ℝ) (hw:∀ i j,0≤w i j)
    (B:I→I→E) (entry:E→J→J→ℂ) (he:∀ x a b,‖entry x a b‖≤‖x‖)
    (q:ℝ) (hB:∀ i,∑ j,w i j*‖B i j‖≤q)
    (i:I×J) :
    ∑ j:I×J,w i.1 j.1*‖entry (B i.1 j.1) i.2 j.2‖≤(Fintype.card J:ℝ)*q := by
  rw [Fintype.sum_prod_type]
  calc
    _≤∑ j:I,∑ b:J,w i.1 j*‖B i.1 j‖ := by
      apply Finset.sum_le_sum
      intro j hj
      exact Finset.sum_le_sum (fun b _=>mul_le_mul_of_nonneg_left (he _ _ _) (hw _ _))
    _=(Fintype.card J:ℝ)*(∑ j:I,w i.1 j*‖B i.1 j‖):=by simp [Finset.sum_mul,Finset.mul_sum,mul_comm]
    _≤_:=mul_le_mul_of_nonneg_left (hB _) (by positivity)

theorem weighted_flatten_col (w:I→I→ℝ) (hw:∀ i j,0≤w i j)
    (B:I→I→E) (entry:E→J→J→ℂ) (he:∀ x a b,‖entry x a b‖≤‖x‖)
    (q:ℝ) (hB:∀ j,∑ i,w i j*‖B i j‖≤q)
    (j:I×J) :
    ∑ i:I×J,w i.1 j.1*‖entry (B i.1 j.1) i.2 j.2‖≤(Fintype.card J:ℝ)*q :=
  weighted_flatten_row (fun i j=>w j i) (fun i j=>hw j i)
    (fun i j=>B j i) (fun x a b=>entry x b a) (fun x a b=>he x b a) q hB j

variable {A:Type*} [Ring A] [DecidableEq I] [DecidableEq J]

def flatten (φ:A→+*Matrix J J ℂ) (B:Matrix I I A) : Matrix (I×J) (I×J) ℂ :=
  fun i j=>φ (B i.1 j.1) i.2 j.2

omit [DecidableEq I] in
theorem flatten_mul (φ:A→+*Matrix J J ℂ) (B C:Matrix I I A) :
    flatten φ (B*C)=flatten φ B*flatten φ C := by
  ext i j
  simp only [flatten,Matrix.mul_apply,map_sum,map_mul,Matrix.sum_apply,Fintype.sum_prod_type]

omit [Fintype I] in
theorem flatten_one (φ:A→+*Matrix J J ℂ) : flatten φ (1:Matrix I I A)=1 := by
  ext i j
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  by_cases h:a=c
  · subst c
    simp [flatten,Matrix.one_apply]
  · simp [flatten,Matrix.one_apply,h]

omit [Fintype I] [DecidableEq I] in
theorem flatten_sub (φ:A→+*Matrix J J ℂ) (B C:Matrix I I A) :
    flatten φ (B-C)=flatten φ B-flatten φ C := by
  ext i j
  simp [flatten]

theorem flatten_defect (φ:A→+*Matrix J J ℂ) (B:Matrix I I A) :
    flatten φ (B*B-1)=flatten φ B*flatten φ B-1 := by rw [flatten_sub,flatten_mul,flatten_one]


variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The actual operator ring in any orthonormal spin-color frame. -/
def hilbertEntries (b:OrthonormalBasis J ℂ V) : (V →L[ℂ] V) →+* Matrix J J ℂ :=
  (LinearMap.toMatrixAlgEquiv b.toBasis).toRingHom.comp ContinuousLinearMap.toLinearMapRingHom

theorem hilbertEntries_norm (b:OrthonormalBasis J ℂ V) (T:V →L[ℂ] V) (i j:J) :
    ‖hilbertEntries b T i j‖≤‖T‖ := by
  have h : hilbertEntries b T i j=(b.toBasis.repr (T (b j))) i := by
    unfold hilbertEntries
    rw [RingHom.comp_apply,ContinuousLinearMap.toLinearMapRingHom_apply]
    exact LinearMap.toMatrixAlgEquiv_apply b.toBasis T.toLinearMap i j
  rw [h]
  change ‖b.repr (T (b j)) i‖≤_
  rw [OrthonormalBasis.repr_apply_apply]
  calc
    _ ≤ ‖b i‖ * ‖T (b j)‖ := norm_inner_le_norm _ _
    _ ≤ _ := by rw [b.norm_eq_one,one_mul]; exact T.le_of_opNorm_le (le_refl _) _ |>.trans_eq (by rw [b.norm_eq_one,mul_one])

#print axioms weighted_flatten_row
#print axioms weighted_flatten_col
#print axioms flatten_mul
#print axioms flatten_one
#print axioms flatten_sub
#print axioms flatten_defect
#print axioms hilbertEntries_norm
end
end XuGap.ActualMagneticBlockFlatten
