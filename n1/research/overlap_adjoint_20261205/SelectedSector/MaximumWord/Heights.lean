import MaximumWord.Product

/-! The optimal comparison product to the fourth power is the Gram product past the first k ordered slots. The assertion is insensitive to ties. -/
namespace XuGap.MaximumWord
noncomputable section
open scoped BigOperators

section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open ModeProduct (spectrum weight)
variable {N k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (E : Fin N ≃ ι)
    (m : Monotone (spectrum D ∘ E)) (u : k ≤ N)
local notation "d" => spectrum D ∘ E
local notation "S" => Finset.univ.filter (fun i => Fin.val (Equiv.symm E i) < k)

include u

omit [Fintype ι] [DecidableEq ι] in
theorem count : (Finset.univ.filter (fun i : Fin N => i.val < k)).card = k := by
  rcases u.eq_or_lt with h|h
  · subst k
    simp
  let l : Fin N := ⟨k,h⟩
  have y : Finset.univ.filter (fun i : Fin N => i.val < k) = Finset.Iio l := by
    ext i
    simp [l,Fin.lt_def]
  rw [y,Fin.card_Iio]

omit [DecidableEq ι] in
theorem size : (S).card = k := by
  rw [Finset.card_filter,← E.sum_comp]
  simpa only [Finset.card_filter,E.symm_apply_apply] using count u

include m in
theorem leading :
    (ModeProduct.leading D k)^4 = suffix d k := by
  have s := size E u
  rcases u.eq_or_lt with e|e
  · subst k
    have a : Fintype.card ι = N := by simpa using Fintype.card_congr E.symm
    have w := ModeProduct.full D
    rw [a] at w
    rw [w,one_pow,suffix]
    simp
  let l : Fin N := ⟨k,e⟩
  have f : ModeProduct.leading D k =
      ∏ i ∈ (S)ᶜ, weight (spectrum D i) := by
    refine Eq.trans (congrArg (ModeProduct.leading D) s.symm) ?_
    refine ModeProduct.exact_product D S (weight (d l)) (Real.sqrt_nonneg _) ?_ ?_
    · intro i hi
      have h : E.symm i ≤ l := Nat.le_of_lt (Finset.mem_filter.mp hi).2
      simpa using ModeProduct.monotone (m h)
    intro i hi
    have h : l ≤ E.symm i :=
      le_of_not_gt (fun t => Finset.mem_compl.mp hi (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i,t⟩))
    simpa using ModeProduct.monotone (m h)
  have b : (S)ᶜ = Finset.univ.filter (fun i => ¬(E.symm i).val < k) := by
    ext i
    simp
  rw [f,← Finset.prod_pow,b,Finset.prod_filter,← E.prod_comp,suffix]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [E.symm_apply_apply,ModeProduct.root (ModeProduct.nonnegative D _),
    ite_not,Function.comp_apply]

end

/-! Put the ordered skew form in a Gram eigenbasis, then pair the equal eigenvalues without mixing distinct heights. -/
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open ModeProduct (spectrum frame)
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (E J : Fin N ≃ ι)
local notation "U" => Subtype.val (frame D)
local notation "d" => spectrum D ∘ E
local notation "G" => diagonal (fun i => ((spectrum D (E i)):ℂ))
local notation "V" => Matrix.submatrix (Subtype.val (frame D)) J E

theorem unitary : (V)ᴴ*V=1 := by
  rw [conjTranspose_submatrix,submatrix_mul_equiv,← star_eq_conjTranspose,
    (frame D).property.1,submatrix_one_equiv]

theorem rotation (M W : Matrix (Fin N) (Fin N) ℂ) (e : Wᴴ*W = 1) :
    (Wᵀ*M*W)ᴴ * (Wᵀ*M*W) = Wᴴ * (Mᴴ*M) * W := by
  have t := congrArg Matrix.transpose (_root_.mul_eq_one_comm.mp e)
  rw [transpose_mul,conjTranspose_transpose,← transpose_conjTranspose,transpose_one] at t
  rw [conjTranspose_mul,conjTranspose_mul,← mul_assoc,← mul_assoc,
    mul_assoc Wᴴ, mul_assoc (Mᴴ),t,mul_one,mul_assoc Wᴴ]

theorem diagonal_form (A : Matrix ι ι ℂ) (a : Aᴴ*A=Dᴴ*D) :
    ((V)ᵀ * A.submatrix J J * V)ᴴ * ((V)ᵀ * A.submatrix J J * V) = G := by
  rw [rotation _ _ (unitary D E J),conjTranspose_submatrix,conjTranspose_submatrix,
    submatrix_mul_equiv,submatrix_mul_equiv,submatrix_mul_equiv,a]
  have h : (U)ᴴ * (Dᴴ*D) * U = diagonal (fun i => (spectrum D i:ℂ)) := by
    rw [← star_eq_conjTranspose,← star_eq_conjTranspose,ModeProduct.diagonalize]
    change star U * (U * diagonal _ * star U) * U = _
    rw [← mul_assoc,← mul_assoc,(frame D).property.1,one_mul,mul_assoc,(frame D).property.1,mul_one]
  rw [h,submatrix_diagonal_equiv]
  rfl

theorem sorted (A : Matrix ι ι ℂ) (sk : Aᵀ = -A) (a : Aᴴ*A = Dᴴ*D)
    (m : Monotone d) (even : Even N) :
    ∃ T : Matrix (Fin N) (Fin N) ℂ, Tᴴ*T = 1 ∧ G*T = T*G ∧
      SkewPairs.paired (((V)*T)ᵀ * A.submatrix J J * (V*T)) := by
  have s : (A.submatrix J J)ᵀ = -(A.submatrix J J) := by
    rw [transpose_submatrix,sk]
    rfl
  obtain ⟨T,t,c,p⟩ := SkewPairs.normal _ d (SkewPairs.preserve_skew _ V s)
    (diagonal_form D E J A a) m even
  refine ⟨T,t,c,?_⟩
  rw [transpose_mul,mul_assoc Tᵀ,← mul_assoc _ V T,mul_assoc Tᵀ]
  exact p

end

/-! A single unitary frame respects every real scalar function of the Gram operator. In particular its source rows are supported on individual singular heights. -/
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open ModeProduct (spectrum frame)
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (E J : Fin N ≃ ι)
local notation "U" => Subtype.val (frame D)
local notation "d" => spectrum D ∘ E
local notation "G" => diagonal (fun i => ((spectrum D (E i)):ℂ))
local notation "V" => Matrix.submatrix (Subtype.val (frame D)) J E
variable (T : Matrix (Fin N) (Fin N) ℂ) (e : Tᴴ*T=1) (c : diagonal (fun i => (spectrum D (E i):ℂ))*T = T*diagonal (fun i => (spectrum D (E i):ℂ)))
    (f : ℝ → ℝ)
local notation "H" => diagonal (fun i => (f (spectrum D (E i)):ℂ))
local notation "W" => V*T
local notation "L" => star D * D
local notation "M" => Matrix.submatrix (cfc f (star D * D)) J J

include e

theorem combined : (W)ᴴ * W = 1 := by
  rw [conjTranspose_mul,← mul_assoc,mul_assoc Tᴴ,unitary,mul_one,e]

omit e in
theorem functions (a : G*T = T*G) : H*T = T*H := by
  ext i j
  rw [diagonal_mul,mul_diagonal,mul_comm]
  by_cases h : T i j = 0
  · simp [h]
  have y := congrArg (fun A => A i j) a
  rw [diagonal_mul,mul_diagonal,mul_comm] at y
  rw [Complex.ofReal_injective (mul_left_cancel₀ h y)]

omit e in
theorem frame_action : M * V = V * H := by
  rw [submatrix_mul_equiv,ModeProduct.evaluate]
  have v : PowerTrace.along (frame D) (fun i => f (spectrum D i)) * U =
      U * diagonal (fun i => (f (spectrum D i):ℂ)) := by
    change (U * diagonal _ * star U) * U = _
    rw [mul_assoc,(frame D).property.1,mul_one]
  rw [v]
  have a : H = (diagonal (fun i => (f (spectrum D i):ℂ))).submatrix E E := by
    rw [submatrix_diagonal_equiv]
    rfl
  rw [a,submatrix_mul_equiv]

omit e in
theorem transport (X Y A B : Matrix (Fin N) (Fin N) ℂ)
    (unit : (X*Y)ᴴ*(X*Y) = 1) (step : A*X = X*B) (tied : B*Y = Y*B) :
    (X*Y)ᴴ*A = B*(X*Y)ᴴ := by
  have a : A*(X*Y) = (X*Y)*B := by rw [← mul_assoc,step,mul_assoc,tied,mul_assoc]
  have k := congrArg (fun R => (X*Y)ᴴ*R*(X*Y)ᴴ) a
  rw [← mul_assoc (X*Y)ᴴ A,mul_assoc _ (X*Y),_root_.mul_eq_one_comm.mp unit,mul_one,
    ← mul_assoc (X*Y)ᴴ (X*Y),unit,one_mul] at k
  exact k

include c in
theorem action : (W)ᴴ * M = H * (W)ᴴ :=
  transport V T M H (combined D E J T e) (frame_action D E J f) (functions D E T f c)

end

end
end XuGap.MaximumWord
#print axioms XuGap.MaximumWord.count
#print axioms XuGap.MaximumWord.size
#print axioms XuGap.MaximumWord.leading
#print axioms XuGap.MaximumWord.unitary
#print axioms XuGap.MaximumWord.rotation
#print axioms XuGap.MaximumWord.diagonal_form
#print axioms XuGap.MaximumWord.sorted
#print axioms XuGap.MaximumWord.combined
#print axioms XuGap.MaximumWord.functions
#print axioms XuGap.MaximumWord.frame_action
#print axioms XuGap.MaximumWord.transport
#print axioms XuGap.MaximumWord.action
