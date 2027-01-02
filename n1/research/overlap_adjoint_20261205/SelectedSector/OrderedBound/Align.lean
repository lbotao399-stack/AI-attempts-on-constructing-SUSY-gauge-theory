import OrderedBound.Basis

/-! Use the Euclidean row norm in the source estimate. Both deletion and right multiplication are contractions under their stated hypotheses. -/
namespace XuGap.OrderedBound
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 Matrix Equiv
open scoped Matrix Matrix.Norms.L2Operator
variable {ι ξ : Type} [Fintype ι] [Fintype ξ]

def length (v : ι → ℂ) := ‖(EuclideanSpace.equiv ι ℂ).symm v‖

theorem length_sq (v : ι → ℂ) : length v ^ 2 = ∑ i, ‖v i‖^2 :=
  EuclideanSpace.norm_sq_eq _

theorem positive (v : ι → ℂ) : 0 ≤ length v := norm_nonneg _

theorem star_length (v : ι → ℂ) : length (star v) = length v := by
  unfold length
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  simp

theorem single [DecidableEq ι] (i : ι) : length (Pi.single i (1:ℂ)) = 1 := by
  unfold length
  rw [EuclideanSpace.norm_eq]
  simp [apply_ite norm,ite_pow]

theorem short {N : ℕ} (v : Fin (N+1) → ℂ) :
    length (fun i : Fin N => v i.succ) ≤ length v := by
  refine le_of_sq_le_sq ?_ (positive v)
  rw [length_sq,length_sq,Fin.sum_univ_succ]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem right [DecidableEq ι] [DecidableEq ξ] (v : ι → ℂ) (A : Matrix ι ξ ℂ) :
    length (v ᵥ* A) ≤ ‖A‖ * length v := by
  rw [← star_length,star_vecMul,← star_length v,← l2_opNorm_conjTranspose A]
  exact l2_opNorm_mulVec Aᴴ ((EuclideanSpace.equiv ι ℂ).symm (star v))

theorem row_bound [DecidableEq ι] [DecidableEq ξ] (A : Matrix ι ξ ℂ) (i : ι) :
    length (A i) ≤ ‖A‖ := by
  have e := right (Pi.single i (1:ℂ)) A
  rwa [single_one_vecMul,single,mul_one] at e

end

/-! Compression by a coordinate injection preserves contractivity. This includes the empty complement at the last source. -/
section
open ActualFiniteSU2OverlapU01 Matrix Equiv
open scoped Matrix Matrix.Norms.L2Operator
variable {ι ξ : Type} [Fintype ι] [Fintype ξ]

theorem isometry [DecidableEq ξ] (E : Matrix ι ξ ℂ) (e : Eᴴ * E = 1) : ‖E‖ ≤ 1 := by
  cases isEmpty_or_nonempty ξ with
  | inl i =>
    rw [show E=0 from Subsingleton.elim _ _,norm_zero]
    exact zero_le_one
  | inr i =>
    have t := l2_opNorm_conjTranspose_mul_self E
    rw [e,norm_one] at t
    nlinarith

theorem compress [DecidableEq ι] [DecidableEq ξ] (A : Matrix ι ι ℂ)
    (e : ξ → ι) (he : Function.Injective e) (h : ‖A‖ ≤ 1) :
    ‖A.submatrix e e‖ ≤ 1 := by
  let E : Matrix ι ξ ℂ := Matrix.of fun i j => if e j = i then 1 else 0
  have a : Eᴴ * E = 1 := by
    ext i j
    simp [Matrix.mul_apply,E,Matrix.one_apply,he.eq_iff,eq_comm]
  have b := isometry E a
  have t : A.submatrix e e = Eᴴ*A*E := by
    ext i j
    simp [E,Matrix.mul_apply]
  rw [t]
  refine (l2_opNorm_mul _ _).trans (mul_le_one₀ ?_ (norm_nonneg _) b)
  refine (l2_opNorm_mul _ _).trans (mul_le_one₀ ?_ (norm_nonneg _) h)
  rwa [l2_opNorm_conjTranspose]

end

/-! The transpose and the matrix itself have operator norm at most one for a unitary change of basis. Its determinant has unit modulus. -/
section
open ActualFiniteSU2OverlapU01 Matrix Equiv
open scoped Matrix Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (T : Matrix ι ι ℂ)

theorem phase (e : Tᴴ * T = 1) : ‖T.det‖ = 1 := by
  have t := congrArg (fun M => ‖Matrix.det M‖) e
  simp only [det_mul,det_conjTranspose,norm_mul,norm_star,det_one,norm_one] at t
  nlinarith [norm_nonneg T.det]

theorem rotated (e : Tᴴ * T = 1) (A : Matrix ι ι ℂ) (h : ‖A‖ ≤ 1) :
    ‖Tᵀ*A*T‖ ≤ 1 := by
  have t := congrArg Matrix.transpose (_root_.mul_eq_one_comm.mp e)
  rw [transpose_mul,conjTranspose_transpose,← transpose_conjTranspose,transpose_one] at t
  refine (norm_mul_le _ _).trans (mul_le_one₀ ?_ (norm_nonneg _) (isometry T e))
  exact (norm_mul_le _ _).trans (mul_le_one₀ (isometry _ t) (norm_nonneg _) h)

def change : Matrix ι ι ℂ := Matrix.of fun i j => star ((b j).ofLp i)

theorem unitary : (change b)ᴴ * change b = 1 := by
  ext i j
  have h := b.inner_eq_ite j i
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [change,Matrix.mul_apply,Matrix.one_apply,dotProduct,eq_comm] using h

omit [DecidableEq ι] in
theorem value (v : ι → ℂ) (j : ι) :
    (v ᵥ* change b) j = inner ℂ (b j) ((EuclideanSpace.equiv ι ℂ).symm v) :=
  (EuclideanSpace.inner_eq_star_dotProduct _ _).symm

end

/-! Complete the normalized first source to an orthonormal basis and read its one surviving coefficient. The vanishing row uses the identity change. -/
section
open ActualFiniteSU2OverlapU01 Matrix Equiv
open scoped Matrix Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (T : Matrix ι ι ℂ)

omit [DecidableEq ι] in
theorem complete (x : EuclideanSpace ℂ ι) (hx : x ≠ 0) (i : ι) :
    ∃ u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι), (‖x‖:ℂ) • u i = x := by
  let v := fun _ : ι => (‖x‖:ℂ)⁻¹ • x
  have e : Orthonormal ℂ (({i} : Set ι).restrict v) := by
    refine ⟨fun _ => norm_smul_inv_norm hx,?_⟩
    intro j k h
    exact (h (Subsingleton.elim _ _)).elim
  obtain ⟨u,t⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    finrank_euclideanSpace e
  refine ⟨u,?_⟩
  rw [t i (Set.mem_singleton i)]
  exact smul_inv_smul₀ (by exact_mod_cast norm_ne_zero_iff.mpr hx) _

theorem align (v : ι → ℂ) (i : ι) :
    ∃ M : Matrix ι ι ℂ, Mᴴ * M = 1 ∧
      (∀ j, j ≠ i → (v ᵥ* M) j = 0) ∧ ‖(v ᵥ* M) i‖ = length v := by
  by_cases a : v = 0
  · subst v
    exact ⟨1,by simp,by simp,by simp [length]⟩
  let x := (EuclideanSpace.equiv ι ℂ).symm v
  have hx : x ≠ 0 := (map_ne_zero_iff _ (EuclideanSpace.equiv ι ℂ).symm.injective).mpr a
  obtain ⟨u,e⟩ := complete x hx i
  have k (j : ι) : (v ᵥ* change u) j = (‖x‖:ℂ) * (if j=i then 1 else 0) := by
    rw [value]
    change inner ℂ (u j) x = _
    conv => lhs; rw [← e]
    rw [inner_smul_right,u.inner_eq_ite]
  refine ⟨change u,unitary u,fun j h => by rw [k,if_neg h,mul_zero],?_⟩
  rw [k,if_pos rfl,mul_one,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  rfl

end

end
end XuGap.OrderedBound
#print axioms XuGap.OrderedBound.length
#print axioms XuGap.OrderedBound.length_sq
#print axioms XuGap.OrderedBound.positive
#print axioms XuGap.OrderedBound.star_length
#print axioms XuGap.OrderedBound.single
#print axioms XuGap.OrderedBound.short
#print axioms XuGap.OrderedBound.right
#print axioms XuGap.OrderedBound.row_bound
#print axioms XuGap.OrderedBound.isometry
#print axioms XuGap.OrderedBound.compress
#print axioms XuGap.OrderedBound.phase
#print axioms XuGap.OrderedBound.rotated
#print axioms XuGap.OrderedBound.change
#print axioms XuGap.OrderedBound.unitary
#print axioms XuGap.OrderedBound.value
#print axioms XuGap.OrderedBound.complete
#print axioms XuGap.OrderedBound.align
