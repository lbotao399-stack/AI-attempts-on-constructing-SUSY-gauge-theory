import ChargeLimit.GDMixed

/-! Block diagonal matrices and a pair of opposite momentum translations on one finite space. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Annulus (axis)
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable {σ : Equiv.Perm K} {X Y Z P T : K → Mat I I}
  {x y a b : ℝ}

def stay (X : K → Mat I I) : Mat (K × I) (K × I) :=
  of fun p q => if p.1 = q.1 then X p.1 p.2 q.2 else 0

def back (σ : Equiv.Perm K) (X : K → Mat I I) : Mat (K × I) (K × I) :=
  of fun p q => if σ p.1 = q.1 then X p.1 p.2 q.2 else 0

def forth (σ : Equiv.Perm K) (X : K → Mat I I) : Mat (K × I) (K × I) :=
  of fun p q => if p.1 = σ q.1 then X q.1 p.2 q.2 else 0

omit [DecidableEq I] in
lemma apply_stay (X : K → Mat I I) (M : Mat (K × I) (K × I)) (p q : K × I) :
    (stay X * M) p q = ∑ i, X p.1 p.2 i * M (p.1,i) q := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [stay]

omit [DecidableEq I] in
lemma left (X Y : K → Mat I I) : stay X * stay Y = stay (fun k => X k * Y k) := by
  ext p q
  rw [apply_stay]
  by_cases h : p.1 = q.1 <;> simp [stay,Matrix.mul_apply,h]

omit [DecidableEq I] in
lemma left_back (X Y : K → Mat I I) (σ : Equiv.Perm K) :
    stay X * back σ Y = back σ (fun k => X k * Y k) := by
  ext p q
  rw [apply_stay]
  by_cases h : σ p.1 = q.1 <;> simp [back,Matrix.mul_apply,h]

omit [DecidableEq I] in
lemma left_forth (X Y : K → Mat I I) (σ : Equiv.Perm K) :
    stay X * forth σ Y = forth σ (fun k => X (σ k) * Y k) := by
  ext p q
  rw [apply_stay]
  by_cases h : p.1 = σ q.1 <;> simp [forth,Matrix.mul_apply,h]

lemma ident (h : ∀ k, P k * T k = 1) : stay P * stay T = 1 := by
  rw [left]
  ext ⟨p,i⟩ ⟨q,j⟩
  simp [stay,h,Matrix.one_apply,Prod.mk.injEq,ite_and]

end ChargeLimit.VectorLoop.FiniteDet
