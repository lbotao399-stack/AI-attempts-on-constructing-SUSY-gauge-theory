import ModeProduct.Nullity

/-! Track the real and imaginary parts of an expression in the actual mass parameter. Both components of each finite product are real polynomials. -/
namespace XuGap.MassPolynomial
noncomputable section
open scoped BigOperators

section
open Polynomial
variable {f g : ℝ → ℂ} {ι : Type}

def PolynomialComponents (f : ℝ → ℂ) : Prop :=
  ∃ p q : ℝ[X], ∀ x, (f x).re = p.eval x ∧ (f x).im = q.eval x

theorem constant (z : ℂ) : PolynomialComponents (fun _ => z) :=
  ⟨C z.re,C z.im,fun _ => by simp⟩

theorem parameter : PolynomialComponents (fun x => (x:ℂ)) :=
  ⟨X,0,fun _ => by simp⟩

theorem add (a : PolynomialComponents f) (b : PolynomialComponents g) :
    PolynomialComponents (fun x => f x + g x) := by
  obtain ⟨p,q,d⟩ := a
  obtain ⟨u,v,e⟩ := b
  exact ⟨p+u,q+v,fun x => by simp [(d x).1,(d x).2,(e x).1,(e x).2]⟩

theorem mul (a : PolynomialComponents f) (b : PolynomialComponents g) :
    PolynomialComponents (fun x => f x * g x) := by
  obtain ⟨p,q,d⟩ := a
  obtain ⟨u,v,e⟩ := b
  exact ⟨p*u-q*v,p*v+q*u,fun x => by simp [Complex.mul_re,Complex.mul_im,
    (d x).1,(d x).2,(e x).1,(e x).2]⟩

theorem sum (s : Finset ι) (w : ι → ℝ → ℂ) (h : ∀ i, PolynomialComponents (w i)) :
    PolynomialComponents (fun x => ∑ i ∈ s, w i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant 0
  | @insert i s a ih =>
    simp only [Finset.sum_insert a]
    exact add (h i) ih

theorem prod (s : Finset ι) (w : ι → ℝ → ℂ) (h : ∀ i, PolynomialComponents (w i)) :
    PolynomialComponents (fun x => ∏ i ∈ s, w i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant 1
  | @insert i s a ih =>
    simp only [Finset.prod_insert a]
    exact mul (h i) ih

end

/-! Expand exactly the original permutation formula, preserving the charge, slot order and pair divisor. -/
section
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2VacuumSign
open Polynomial
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n)
local notation "D" => overlap U
local notation "d" => ModeProduct.spectrum D

theorem entry (i k : Slot n) :
    PolynomialComponents (fun m => majoranaMatrix U m i k) := by
  simp only [majoranaMatrix,Matrix.mul_apply,RelativeWord.line,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul]
  exact sum _ (fun l m => charge i l * (D l k + (m:ℂ) * (1-D) l k))
    (fun _ => mul (constant _) (add (constant _) (mul parameter (constant _))))

theorem pfaffian (N : ℕ) (A : ℝ → Matrix (Fin N) (Fin N) ℂ)
    (a : ∀ i k, PolynomialComponents (fun m => A m i k)) :
    PolynomialComponents (fun m => pfaffianOrdered N (A m)) := by
  unfold pfaffianOrdered orderedWord
  by_cases h : N = 0
  · simp only [dif_pos h]
    exact constant _
  by_cases e : 0 ≤ N ∧ (N-0)%2 = 0
  · simp only [dif_neg h,if_pos e,div_eq_mul_inv]
    apply mul _ (constant _)
    apply sum _ (fun p m => _)
    intro i
    apply mul (constant _)
    apply prod _ (fun p m => _)
    intro j
    exact a _ _
  · simp only [dif_neg h,if_neg e]
    exact constant _

theorem representation :
    ∃ p : ℝ[X], ∀ m : ℝ, p.eval m = (vacuum U m).re := by
  obtain ⟨p,_,h⟩ := pfaffian (slotCount n) (fun m => orderedMatrix (majoranaMatrix U m))
    (fun i k => entry U ((slotOrder n).symm i) ((slotOrder n).symm k))
  exact ⟨p,fun m => (h m).1.symm⟩

def pf := (representation U).choose

theorem value (m : ℝ) : (pf U).eval m = (vacuum U m).re :=
  (representation U).choose_spec m

include g even in
theorem fourth :
    (pf U)^4 = ∏ i, (C (d i) + C (1-d i)*X^2) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioc_infinite (zero_lt_one : (0:ℝ) < 1)).mono
  intro m h
  change eval m _ = eval m _
  rw [eval_pow,value,ModeProduct.product_formula β U g m h.1 h.2 even]
  change _ = evalRingHom m _
  rw [map_prod]
  exact Finset.prod_congr rfl (fun _ _ => by simp [mul_comm])

include g lo even in
theorem at_one : (pf U).eval 1 = 1 := by
  have h := ModeProduct.product_formula β U g 1 zero_lt_one le_rfl even
  have a := actual_pointwise_massive_positive ⟨n,lo,even⟩ β U g 1 zero_lt_one le_rfl
  rw [value]
  apply (pow_left_inj₀ a.le zero_le_one (by decide : 4 ≠ 0)).mp
  simpa using h

end

end
end XuGap.MassPolynomial
#print axioms XuGap.MassPolynomial.PolynomialComponents
#print axioms XuGap.MassPolynomial.constant
#print axioms XuGap.MassPolynomial.parameter
#print axioms XuGap.MassPolynomial.add
#print axioms XuGap.MassPolynomial.mul
#print axioms XuGap.MassPolynomial.sum
#print axioms XuGap.MassPolynomial.prod
#print axioms XuGap.MassPolynomial.entry
#print axioms XuGap.MassPolynomial.pfaffian
#print axioms XuGap.MassPolynomial.representation
#print axioms XuGap.MassPolynomial.pf
#print axioms XuGap.MassPolynomial.value
#print axioms XuGap.MassPolynomial.fourth
#print axioms XuGap.MassPolynomial.at_one
