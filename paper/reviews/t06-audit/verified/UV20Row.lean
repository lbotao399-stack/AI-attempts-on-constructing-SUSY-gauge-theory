import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite row coisometry on the actual disjoint cell/digit chart.
The gauge transport matrices are parameterized by their exact real orthogonal
rows, later instantiated by Paper.adjoint of corner path transports. -/
open Matrix
namespace UV20Row
variable {X D Spin Color : Type*}
variable [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
variable [Fintype Spin] [DecidableEq Spin] [Fintype Color] [DecidableEq Color]

def Q (w : ℂ) (A : X → D → Matrix Color Color ℂ) :
    Matrix (X × Spin × Color) ((X × D) × Spin × Color) ℂ :=
  of fun p q =>
    if p.1 = q.1.1 then
      if p.2.1 = q.2.1 then w * A p.1 q.1.2 p.2.2 q.2.2 else 0
    else 0

omit [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] in
lemma colorPair (A : X → D → Matrix Color Color ℂ)
    (hA : ∀ x d, A x d * (A x d)ᵀ = 1)
    (x : X) (d : D) (a b : Color) :
    ∑ k, A x d a k * A x d b k = (1 : Matrix Color Color ℂ) a b := by
  have h := congrArg (fun M : Matrix Color Color ℂ => M a b) (hA x d)
  simpa only [Matrix.mul_apply,Matrix.transpose_apply] using h

omit [DecidableEq D] in
theorem Q_Qt (w : ℂ) (A : X → D → Matrix Color Color ℂ)
    (hA : ∀ x d, A x d * (A x d)ᵀ = 1)
    (hw : (Fintype.card D : ℂ) * (w*w) = 1) :
    Q (Spin:=Spin) w A * (Q (Spin:=Spin) w A)ᵀ = 1 := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply]
  by_cases hx : x=y
  · subst y
    by_cases hs : s=t
    · subst t
      have h : ∀ d : D, (∑ k, (w*A x d a k)*(w*A x d b k)) =
          (w*w)*(1 : Matrix Color Color ℂ) a b := by
        intro d
        rw [← colorPair A hA]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp only [ite_mul, mul_ite, zero_mul,mul_zero,← ite_and,and_self]
      simp [ite_and,Finset.sum_ite_irrel]
      simp_rw [h]
      simp [nsmul_eq_mul,hw,Matrix.one_apply]
    · have hz : ∀ (z : X) (u : Spin), ¬ ((x=z ∧ t=u) ∧ x=z ∧ s=u) :=
        fun z u h => hs (h.2.2.trans h.1.2.symm)
      simp [ite_mul,mul_ite,← ite_and,hz,hs]
  · have hz : ∀ (z : X) (u : Spin), ¬ ((y=z ∧ t=u) ∧ x=z ∧ s=u) :=
      fun z u h => hx (h.2.1.trans h.1.1.symm)
    simp [ite_mul,mul_ite,← ite_and,hz,hx]

omit [DecidableEq D] in
theorem Q81_Qt (A : X → (Fin 4 → Fin 3) → Matrix Color Color ℂ)
    (hA : ∀ x d, A x d * (A x d)ᵀ = 1) :
    Q (Spin:=Spin) (1/9:ℂ) A * (Q (Spin:=Spin) (1/9:ℂ) A)ᵀ = 1 := by
  apply Q_Qt _ A hA
  norm_num [Fintype.card_fun]

/-- Matrix acting on spin, identically on site and color. -/
def spinOperator {Y : Type*} [DecidableEq Y] (B : Matrix Spin Spin ℂ) :
    Matrix (Y × Spin × Color) (Y × Spin × Color) ℂ :=
  of fun p q => if p.1=q.1 ∧ p.2.2=q.2.2 then B p.2.1 q.2.1 else 0

theorem Q_spin (w : ℂ) (A : X → D → Matrix Color Color ℂ) (B : Matrix Spin Spin ℂ) :
    spinOperator (Y:=X) B * Q w A = Q w A * spinOperator (Y:=X×D) B := by
  ext ⟨x,s,a⟩ ⟨⟨y,d⟩,t,b⟩
  simp only [Matrix.mul_apply, spinOperator,Q,Matrix.of_apply,Fintype.sum_prod_type]
  by_cases hx : x=y
  · subst y
    simp [mul_ite,ite_and,eq_comm,mul_comm,mul_left_comm]
  · simp [ite_mul,mul_ite,ite_and,hx]

theorem Q_spin_charge (w : ℂ) (A : X → D → Matrix Color Color ℂ)
    (hA : ∀ x d, A x d * (A x d)ᵀ = 1)
    (hw : (Fintype.card D : ℂ) * (w*w) = 1) (B : Matrix Spin Spin ℂ) :
    Q w A * spinOperator (Y:=X×D) B * (Q w A)ᵀ = spinOperator (Y:=X) B := by
  rw [← Q_spin,Matrix.mul_assoc,Q_Qt w A hA hw,Matrix.mul_one]

#print axioms Q_spin_charge
#print axioms Q81_Qt
#print axioms Q_Qt
end UV20Row
