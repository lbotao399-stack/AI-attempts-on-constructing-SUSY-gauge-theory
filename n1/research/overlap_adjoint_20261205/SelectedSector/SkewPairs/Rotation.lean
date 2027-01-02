import ReducedHeights.Selection

/-! In a Gram eigenbasis the skew form couples only equal eigenvalues. A change of basis within one eigenspace preserves the same diagonal. -/
namespace XuGap.SkewPairs
noncomputable section
open scoped BigOperators

section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (d : ι → ℝ) (sk : Aᵀ = -A) (g : Aᴴ * A = diagonal (fun i => (d i : ℂ)))
local notation "G" => diagonal (fun i => (d i : ℂ))

include sk

omit [Fintype ι] [DecidableEq ι] in
theorem skew (i j : ι) : A j i = -A i j := congrFun (congrFun sk i) j

omit [Fintype ι] [DecidableEq ι] in
theorem zero_diagonal (i : ι) : A i i = 0 := by
  have t := skew A sk i i
  exact neg_eq_self.mp t.symm

include g

theorem other : A * Aᴴ = G := by
  have e := congrArg Matrix.transpose g
  have y : (Aᴴ)ᵀ = -Aᴴ := by rw [conjTranspose_transpose,← transpose_conjTranspose,sk,conjTranspose_neg]
  rw [transpose_mul,sk,y,neg_mul_neg,diagonal_transpose] at e
  exact e

theorem support (i j : ι) (h : A i j ≠ 0) : d i = d j := by
  have e : G * A = A * G := by rw [← other A d sk g,mul_assoc,g,other A d sk g]
  have t := congrFun (congrFun e i) j
  rw [diagonal_mul,mul_diagonal,mul_comm (A i j)] at t
  exact Complex.ofReal_injective (mul_right_cancel₀ h t)

theorem squares (i : ι) : (∑ j, ‖A i j‖^2) = d i := by
  apply Complex.ofReal_injective
  have e := congrFun (congrFun (other A d sk g) i) i
  rw [diagonal_apply_eq,Matrix.mul_apply] at e
  rw [← e,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem empty (i : ι) (h : d i = 0) (j : ι) : A i j = 0 := by
  have y := (squares A d sk g i).trans h
  have a := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp y j (Finset.mem_univ _)
  simpa using a

end

/-! Extend a unitary change on a subset of coordinates by the identity. Record its action on rows and on the prescribed diagonal. -/
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → Prop) [DecidablePred p]
    (T : Matrix (Subtype p) (Subtype p) ℂ)
    (e : Tᴴ * T = 1)

def extend : Matrix ι ι ℂ :=
  Matrix.of fun i j => if hj : p j then
    if hi : p i then T ⟨i,hi⟩ ⟨j,hj⟩ else 0
    else if i = j then 1 else 0

omit [Fintype ι] in
theorem fixed (i : ι) (hi : ¬p i) (j : ι) :
    extend p T j i = if j=i then 1 else 0 := by
  simp [extend,hi]

omit [Fintype ι] in
theorem inside (i : Subtype p) (j : ι) (hj : p j) :
    extend p T i.1 j = T i ⟨j,hj⟩ := by simp [extend,hj,i.property]

omit [Fintype ι] in
theorem outside (i : Subtype (fun k => ¬p k)) (j : ι) (hj : p j) :
    extend p T i.1 j = 0 := by simp [extend,hj,i.property]

theorem move (v : ι → ℂ) (j : ι) (hj : p j) :
    (v ᵥ* extend p T) j = ((fun i : Subtype p => v i.1) ᵥ* T) ⟨j,hj⟩ := by
  rw [vecMul,dotProduct,← Fintype.sum_subtype_add_sum_subtype p]
  simp [inside p T _ j hj,outside p T _ j hj,vecMul,dotProduct]

theorem still (v : ι → ℂ) (j : ι) (hj : ¬p j) : (v ᵥ* extend p T) j = v j := by
  simp [vecMul,dotProduct,fixed p T j hj]

include e in
theorem unitary : (extend p T)ᴴ * extend p T = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  by_cases hi : p i
  · by_cases hj : p j
    · have h := congrArg (fun W => W (⟨i,hi⟩ : Subtype p) ⟨j,hj⟩) e
      rw [← Fintype.sum_subtype_add_sum_subtype p]
      simpa [inside p T _ i hi,inside p T _ j hj,outside p T _ i hi,
        outside p T _ j hj,Matrix.one_apply,Matrix.mul_apply,Subtype.ext_iff] using h
    have t : i ≠ j := fun h => hj (h ▸ hi)
    simp only [fixed p T j hj,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,conjTranspose_apply,if_neg t]
    simp [extend,hi,hj]
  by_cases hj : p j
  · have t : i ≠ j := fun h => hi (h.symm ▸ hj)
    simp [fixed p T i hi,t]
    simp [extend,hi,hj]
  simp [fixed p T i hi,fixed p T j hj,eq_comm]

theorem diagonal_fixed (d : ι → ℝ) (h : ∀ i j, p i → p j → d i = d j) :
    diagonal (fun i => (d i : ℂ)) * extend p T = extend p T * diagonal (fun i => (d i : ℂ)) := by
  ext i j
  rw [diagonal_mul,mul_diagonal]
  by_cases hi : p i <;> by_cases hj : p j
  · rw [h i j hi hj,mul_comm]
  all_goals by_cases t : i = j
  all_goals first | rw [t,mul_comm] | simp [extend,hi,hj,t]

end

/-! Rotate only inside a repeated Gram eigenspace, leaving the selected coordinate fixed. The rotated row then has a single possible partner. -/
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (d : ι → ℝ) (sk : Aᵀ = -A) (g : Aᴴ * A = diagonal (fun i => (d i : ℂ)))
local notation "G" => diagonal (fun i => (d i : ℂ))

omit [DecidableEq ι] in
theorem preserve_skew (T : Matrix ι ι ℂ) (h : Aᵀ = -A) : (Tᵀ*A*T)ᵀ = -(Tᵀ*A*T) := by
  rw [transpose_mul,transpose_mul,h,transpose_transpose,neg_mul,mul_neg,mul_assoc]

theorem preserve_gram (T : Matrix ι ι ℂ) (e : Tᴴ*T=1) (b : G*T=T*G)
    (a : Aᴴ*A=G) : (Tᵀ*A*T)ᴴ * (Tᵀ*A*T) = G := by
  have t := congrArg Matrix.transpose (_root_.mul_eq_one_comm.mp e)
  rw [transpose_mul,conjTranspose_transpose,← transpose_conjTranspose,transpose_one] at t
  rw [conjTranspose_mul,conjTranspose_mul,← mul_assoc,← mul_assoc,
    mul_assoc Tᴴ, mul_assoc (Aᴴ),t,mul_one,mul_assoc Tᴴ,a,mul_assoc,b,← mul_assoc,e,one_mul]

theorem rotate (i j : ι) (u : i ≠ j) (b : d i = d j)
    (a : ∀ l, A i l ≠ 0 → i ≠ l ∧ d i = d l) :
    ∃ T : Matrix ι ι ℂ, Tᴴ*T = 1 ∧ G*T = T*G ∧ ∀ l, l≠j → (Tᵀ*A*T) i l = 0 := by
  classical
  let p : ι → Prop := fun l => i ≠ l ∧ d i = d l
  have hi : ¬p i := fun h => h.1 rfl
  have hj : p j := ⟨u,b⟩
  obtain ⟨T,e,h,_⟩ := OrderedBound.align (fun k : Subtype p => A i k.1) ⟨j,hj⟩
  refine ⟨extend p T,unitary p T e,diagonal_fixed p T d (fun _ _ x y => x.2.symm.trans y.2),?_⟩
  intro l hl
  have r : ((extend p T)ᵀ * A) i = A i := by
    funext k
    simp [Matrix.mul_apply,fixed p T i hi]
  change (((extend p T)ᵀ * A) i ᵥ* extend p T) l = _
  rw [r]
  by_cases hl' : p l
  · rw [move p T _ l hl']
    exact h _ (fun v => hl (congrArg Subtype.val v))
  rw [still p T _ l hl']
  exact by_contra (fun hn => hl' (a l hn))

end

end
end XuGap.SkewPairs
#print axioms XuGap.SkewPairs.skew
#print axioms XuGap.SkewPairs.zero_diagonal
#print axioms XuGap.SkewPairs.other
#print axioms XuGap.SkewPairs.support
#print axioms XuGap.SkewPairs.squares
#print axioms XuGap.SkewPairs.empty
#print axioms XuGap.SkewPairs.extend
#print axioms XuGap.SkewPairs.fixed
#print axioms XuGap.SkewPairs.inside
#print axioms XuGap.SkewPairs.outside
#print axioms XuGap.SkewPairs.move
#print axioms XuGap.SkewPairs.still
#print axioms XuGap.SkewPairs.unitary
#print axioms XuGap.SkewPairs.diagonal_fixed
#print axioms XuGap.SkewPairs.preserve_skew
#print axioms XuGap.SkewPairs.preserve_gram
#print axioms XuGap.SkewPairs.rotate
