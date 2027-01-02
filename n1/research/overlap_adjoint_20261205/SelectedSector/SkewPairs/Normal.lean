import SkewPairs.Complement

/-! Extend a rotation on trailing coordinates by fixing the first coordinate. Congruence restricts exactly to the trailing principal submatrix. -/
namespace XuGap.SkewPairs
noncomputable section
open scoped BigOperators

section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {N : ℕ} (T : Matrix (Fin N) (Fin N) ℂ)
    (e : Tᴴ * T = 1)

def pad : Matrix (Fin (N+1)) (Fin (N+1)) ℂ :=
  Matrix.of (Fin.cons (Fin.cons 1 (fun _ => 0)) (fun i => Fin.cons 0 (T i)))

theorem origin : pad T 0 0 = 1 := by simp [pad]
theorem left (i : Fin N) : pad T i.succ 0 = 0 := by simp [pad]
theorem top (i : Fin N) : pad T 0 i.succ = 0 := by simp [pad]
theorem bottom (i l : Fin N) : pad T i.succ l.succ = T i l := by simp [pad]

include e in
theorem pad_unitary : (pad T)ᴴ * pad T = 1 := by
  ext i l
  refine Fin.cases ?_ (fun r => ?_) i <;> refine Fin.cases ?_ (fun s => ?_) l
  all_goals simp only [mul_apply,conjTranspose_apply,Fin.sum_univ_succ,origin,left,top,bottom]
  · simp
  · simp [(Fin.succ_ne_zero s).symm]
  · simp
  · simpa [Matrix.mul_apply,Matrix.one_apply] using congrArg (fun W => W r s) e

theorem pad_diagonal (d : Fin (N+1) → ℝ)
    (c : diagonal (fun i => (d i.succ : ℂ))*T = T*diagonal (fun i => (d i.succ : ℂ))) :
    diagonal (fun i => (d i : ℂ))*pad T = pad T*diagonal (fun i => (d i : ℂ)) := by
  ext i l
  rw [diagonal_mul,mul_diagonal]
  refine Fin.cases ?_ (fun r => ?_) i <;> refine Fin.cases ?_ (fun s => ?_) l
  all_goals simp only [origin,left,top,bottom,one_mul,mul_one,mul_zero,zero_mul]
  simpa only [diagonal_mul,mul_diagonal] using congrArg (fun W => W r s) c

theorem restrict (A : Matrix (Fin (N+1)) (Fin (N+1)) ℂ) :
    ((pad T)ᵀ * A * pad T).submatrix Fin.succ Fin.succ =
      Tᵀ * (A.submatrix Fin.succ Fin.succ) * T := by
  ext i l
  simp [Matrix.mul_apply,Fin.sum_univ_succ,top,bottom]

end

/-! Successive pairs are isolated in order. A rotation of the complement leaves the first two coordinates uncoupled from that complement. -/
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {N : ℕ} (A : Matrix (Fin (N+2)) (Fin (N+2)) ℂ)
    (sk : Aᵀ = -A)
    (x : ∀ l : Fin N, A 0 l.succ.succ = 0)
    (y : ∀ l : Fin N, A (Fin.succ (0 : Fin (N+1))) l.succ.succ = 0)
    (T : Matrix (Fin N) (Fin N) ℂ)
local notation "tail" => fun l : Fin N => Fin.succ (Fin.succ l)
local notation "Z" => pad (pad T)
local notation "R" => (pad (pad T))ᵀ * A * (pad (pad T))

def paired {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) : Prop :=
  ∀ i l, i.val / 2 ≠ l.val / 2 → M i l = 0

include sk x y in
theorem build (h : paired (A.submatrix tail tail)) : paired A := by
  intro i l b
  cases i using Fin.cases with
  | zero =>
    cases l using Fin.cases with
    | zero => exact (b rfl).elim
    | succ l =>
      cases l using Fin.cases with
      | zero => exact (b (by change 0 / 2 = (1:ℕ) / 2; decide)).elim
      | succ l => exact x l
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      cases l using Fin.cases with
      | zero => exact (b (by change 1 / 2 = (0:ℕ) / 2; decide)).elim
      | succ l =>
        cases l using Fin.cases with
        | zero => exact (b rfl).elim
        | succ l => exact y l
    | succ i =>
      cases l using Fin.cases with
      | zero => rw [skew A sk,x,neg_zero]
      | succ l =>
        cases l using Fin.cases with
        | zero => rw [skew A sk,y,neg_zero]
        | succ l =>
          simp only [Fin.val_succ] at b
          exact h i l (by omega)

theorem reduced :
    (R).submatrix tail tail = Tᵀ * (A.submatrix tail tail) * T := by
  change (((Z)ᵀ*A*Z).submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ = _
  rw [restrict,restrict]
  rfl

include sk x y in
theorem append (h : paired (Tᵀ * (A.submatrix tail tail) * T)) : paired R := by
  apply build R (preserve_skew A Z sk)
  · intro l
    simp [Matrix.mul_apply,Fin.sum_univ_succ,origin,left,top,bottom,x]
  · intro l
    simp only [Matrix.mul_apply,transpose_apply,Fin.sum_univ_succ,origin,left,top,bottom,y,zero_mul,mul_zero,zero_add,add_zero,one_mul,Finset.sum_const_zero]
  rwa [reduced]

end

/-! A unitary congruence preserving the ordered Gram diagonal puts the skew form into successive pairs. Zero and repeated eigenvalues are permitted. -/
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (d : Fin N → ℝ)
    (sk : Aᵀ = -A) (g : Aᴴ * A = diagonal (fun i => (d i : ℂ)))
    (m : Monotone d) (even : Even N)
local notation "G" => diagonal (fun i => (d i : ℂ))

include sk g m even in
theorem normal :
    ∃ T : Matrix (Fin N) (Fin N) ℂ, Tᴴ*T = 1 ∧ G*T = T*G ∧ paired (Tᵀ*A*T) := by
  induction N using Nat.twoStepInduction with
  | zero => exact ⟨1,by simp,by simp,fun i => Fin.elim0 i⟩
  | one => simp at even
  | more n ih _ =>
    have he : Even n := by rw [Nat.even_iff] at even ⊢; omega
    obtain ⟨T,e,c,y⟩ := first A d sk g m he
    let B := Tᵀ*A*T
    have s : Bᵀ = -B := preserve_skew A T sk
    have b : Bᴴ*B = diagonal (fun i => (d i : ℂ)) := preserve_gram A d T e c g
    have q := equal A d sk g m he
    let τ := fun i : Fin n => i.succ.succ
    have u : Monotone (d ∘ τ) := fun _ _ z => m
      (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr z))
    obtain ⟨S,f,h,a⟩ := ih (B.submatrix τ τ) (d ∘ τ) (skew_tail B s)
      (gram_tail B d s b y q) u he
    let R := pad (pad S)
    have r : Rᴴ*R = 1 := pad_unitary _ (pad_unitary S f)
    have w : diagonal (fun i => (d i : ℂ))*R = R*diagonal (fun i => (d i : ℂ)) :=
      pad_diagonal (pad S) d (pad_diagonal S (fun i => d i.succ) h)
    refine ⟨T*R,?_,?_,?_⟩
    · rw [conjTranspose_mul,← mul_assoc,mul_assoc Rᴴ,e,mul_one,r]
    · rw [← mul_assoc,c,mul_assoc,w,← mul_assoc]
    rw [transpose_mul,mul_assoc Rᵀ,← mul_assoc _ T R, mul_assoc Rᵀ]
    exact append B s (fun l => y _ ((Fin.succ_injective _).ne (Fin.succ_ne_zero l)))
      (fun l => partner B d s b y q _ (Fin.succ_ne_zero _)) S a

end

end
end XuGap.SkewPairs
#print axioms XuGap.SkewPairs.pad
#print axioms XuGap.SkewPairs.origin
#print axioms XuGap.SkewPairs.left
#print axioms XuGap.SkewPairs.top
#print axioms XuGap.SkewPairs.bottom
#print axioms XuGap.SkewPairs.pad_unitary
#print axioms XuGap.SkewPairs.pad_diagonal
#print axioms XuGap.SkewPairs.restrict
#print axioms XuGap.SkewPairs.paired
#print axioms XuGap.SkewPairs.build
#print axioms XuGap.SkewPairs.reduced
#print axioms XuGap.SkewPairs.append
#print axioms XuGap.SkewPairs.normal
