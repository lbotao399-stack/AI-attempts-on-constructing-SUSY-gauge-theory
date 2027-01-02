import MassPolynomial.Source

/-! Every nonconstant divisor of a finite spectral block has a degree-one or degree-two divisor. This survives passing to arbitrary subproducts and divisors. -/
namespace XuGap.BalancedMass
noncomputable section
open scoped BigOperators

section
open Polynomial
open MassPolynomial (Aligned Stable truncate partial_lower positive pf value)
variable {p q r s : ℝ[X]}

def SmallFactors (p : ℝ[X]) : Prop :=
  ∀ q : ℝ[X], q ∣ p → 0 < q.natDegree →
    ∃ r : ℝ[X], r ∣ q ∧ 0 < r.natDegree ∧ r.natDegree ≤ 2

theorem small (z : p ≠ 0) (h : p.natDegree ≤ 2) : SmallFactors p :=
  fun a d e => ⟨a,dvd_refl _,e,(natDegree_le_of_dvd d z).trans h⟩

theorem inherit (a : SmallFactors p) (d : q ∣ p) : SmallFactors q :=
  fun r t => a r (dvd_trans t d)

theorem join (a : SmallFactors p) (b : SmallFactors q) : SmallFactors (p*q) := by
  intro f d h
  obtain ⟨r,s,u,v,e⟩ := exists_dvd_and_dvd_of_dvd_mul d
  have z : f ≠ 0 := by intro w; simp [w] at h
  rw [e] at z h ⊢
  rw [natDegree_mul (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)] at h
  by_cases t : 0 < r.natDegree
  · obtain ⟨w,l,i,j⟩ := a r u t
    exact ⟨w,dvd_mul_of_dvd_left l _,i,j⟩
  obtain ⟨w,l,i,j⟩ := b s v (by omega)
  exact ⟨w,dvd_mul_of_dvd_right l _,i,j⟩

theorem blocks {ι : Type} (s : Finset ι) (f : ι → ℝ[X])
    (h : ∀ i, SmallFactors (f i)) : SmallFactors (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact small one_ne_zero (by simp)
  | @insert i s a ih => rw [Finset.prod_insert a]; exact join (h i) ih

theorem factor (x : ℝ) : SmallFactors (C x + C (1-x)*X^2) := by
  apply small
  · intro h
    have t := congrArg (eval 1) h
    simp at t
  · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)

end

/-! Move one small factor from the larger divisor to the smaller one while preserving both divisibilities and their exact product. -/
section
open Polynomial
open MassPolynomial (Aligned Stable truncate partial_lower positive pf value)
variable {p q r s : ℝ[X]}

theorem transfer (z : p ≠ 0) (u : q ∣ p) (v : r ∣ p)
    (b : SmallFactors q) (h : r.natDegree + 2 < q.natDegree) :
    ∃ x y : ℝ[X], x ∣ p ∧ y ∣ p ∧ q*r = x*y ∧
      x.natDegree < q.natDegree ∧ y.natDegree < q.natDegree := by
  have qz := ne_zero_of_dvd_ne_zero z u
  have rz := ne_zero_of_dvd_ne_zero z v
  obtain ⟨w,e⟩ := v
  have a : q ∣ r*w := e ▸ u
  obtain ⟨f,g,d,c,t⟩ := exists_dvd_and_dvd_of_dvd_mul a
  have gz := qz
  rw [t] at gz
  have l := natDegree_le_of_dvd d rz
  have k : q.natDegree = f.natDegree + g.natDegree := by
    rw [t,natDegree_mul (left_ne_zero_of_mul gz) (right_ne_zero_of_mul gz)]
  have j : g ∣ q := t ▸ dvd_mul_left _ _
  obtain ⟨a,u₁,u₂,u₃⟩ := b g j (by omega)
  have az : a ≠ 0 := by intro x; simp [x] at u₂
  obtain ⟨x,y⟩ := dvd_trans u₁ j
  refine ⟨x,r*a,?_,?_,?_,?_,?_⟩
  · exact dvd_trans (show x ∣ q by rw [y]; exact dvd_mul_left _ _) u
  · rw [e]
    exact mul_dvd_mul_left _ (dvd_trans u₁ c)
  · rw [y]
    ring
  · rw [y] at qz ⊢
    rw [natDegree_mul az (right_ne_zero_of_mul qz)]
    omega
  · rw [natDegree_mul rz az]
    omega

theorem split_square (z : p ≠ 0) (a : SmallFactors q) (u : q ∣ p*p) :
    ∃ x y : ℝ[X], x ∣ p ∧ y ∣ p ∧ q=x*y ∧
      2*x.natDegree ≤ q.natDegree+2 ∧ 2*y.natDegree ≤ q.natDegree+2 := by
  classical
  let B := fun j : ℕ => ∃ x y : ℝ[X], x ∣ p ∧ y ∣ p ∧ q=x*y ∧
    x.natDegree ≤ j ∧ y.natDegree ≤ j
  have h : ∃ j, B j := by
    obtain ⟨x,y,l,r,e⟩ := exists_dvd_and_dvd_of_dvd_mul u
    exact ⟨_,x,y,l,r,e,le_max_left _ _,le_max_right _ _⟩
  obtain ⟨x,y,l,r,e,c,d⟩ := Nat.find_spec h
  have h₁ : q.natDegree = x.natDegree + y.natDegree := by
    rw [e,natDegree_mul (ne_zero_of_dvd_ne_zero z l) (ne_zero_of_dvd_ne_zero z r)]
  have j (f g : ℝ[X]) (t : q=f*g) (u : f ∣ p) (v : g ∣ p) (w : f.natDegree ≤ Nat.find h) :
      f.natDegree ≤ g.natDegree + 2 := by
    by_contra! k
    have s := inherit a (show f ∣ q by rw [t]; exact dvd_mul_right _ _)
    obtain ⟨i,o,u',v',t',s',h'⟩ := transfer z u v s k
    have m := Nat.find_min' h (show B (max i.natDegree o.natDegree) from
      ⟨i,o,u',v',t.trans t',le_max_left _ _,le_max_right _ _⟩)
    omega
  have f := j x y e l r c
  have g := j y x (e.trans (mul_comm _ _)) r l d
  exact ⟨x,y,l,r,e,by omega,by omega⟩

end

end
end XuGap.BalancedMass
#print axioms XuGap.BalancedMass.SmallFactors
#print axioms XuGap.BalancedMass.small
#print axioms XuGap.BalancedMass.inherit
#print axioms XuGap.BalancedMass.join
#print axioms XuGap.BalancedMass.blocks
#print axioms XuGap.BalancedMass.factor
#print axioms XuGap.BalancedMass.transfer
#print axioms XuGap.BalancedMass.split_square
