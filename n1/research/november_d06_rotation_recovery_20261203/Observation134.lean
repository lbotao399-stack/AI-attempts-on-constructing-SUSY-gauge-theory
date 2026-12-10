import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace D06Observation134

/-- The exact cancellation on any nontrivial Boolean interval of the
Kruskal partition. Its existence for the list graph is the separate
finite combinatorial argument in the text. -/
theorem alternatingBoolean {α : Type*} [DecidableEq α] (s : Finset α)
    (hs : s.Nonempty) :
    (∑ t ∈ s.powerset, (-1 : ℤ)^t.card) = 0 := by
  obtain ⟨a, ha⟩ := hs
  have hnot : a ∉ s.erase a := Finset.notMem_erase a s
  have hre : insert a (s.erase a) = s := Finset.insert_erase ha
  rw [← hre, Finset.sum_powerset_insert hnot]
  have hh : (∑ t ∈ (s.erase a).powerset, (-1 : ℤ)^(insert a t).card) =
      -(∑ t ∈ (s.erase a).powerset, (-1 : ℤ)^t.card) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    have hn : a ∉ t := fun h => hnot ((Finset.mem_powerset.mp ht) h)
    rw [Finset.card_insert_of_notMem hn, pow_succ]
    ring
  rw [hh, add_neg_cancel]

abbrev Q := ℝ × ℝ × ℝ × ℝ

def qmul (a b : Q) : Q :=
  (a.1*b.1-a.2.1*b.2.1-a.2.2.1*b.2.2.1-a.2.2.2*b.2.2.2,
   a.1*b.2.1+a.2.1*b.1+a.2.2.1*b.2.2.2-a.2.2.2*b.2.2.1,
   a.1*b.2.2.1-a.2.1*b.2.2.2+a.2.2.1*b.1+a.2.2.2*b.2.1,
   a.1*b.2.2.2+a.2.1*b.2.2.1-a.2.2.1*b.2.1+a.2.2.2*b.1)

def qconj (a : Q) : Q := (a.1,-a.2.1,-a.2.2.1,-a.2.2.2)

def qi : Q := (0,1,0,0)
def qj : Q := (0,0,1,0)

/-- Actual adjoint half-turns on the quaternion Lie algebra. -/
theorem conjI (x y z : ℝ) :
    qmul (qmul qi (0,x,y,z)) (qconj qi) = (0,x,-y,-z) := by
  simp [qmul,qconj,qi]

theorem conjJ (x y z : ℝ) :
    qmul (qmul qj (0,x,y,z)) (qconj qj) = (0,-x,y,-z) := by
  simp [qmul,qconj,qj]

/-- Each differential on an independently varying chord is a real linear
functional on the imaginary quaternions. Invariance under the two actual
half-turns forces it to vanish, without an abelian curvature assumption. -/
theorem noInvariantTangent (a b c : ℝ)
    (hi : ∀ x y z : ℝ, a*x+b*y+c*z = a*x+b*(-y)+c*(-z))
    (hj : ∀ x y z : ℝ, a*x+b*y+c*z = a*(-x)+b*y+c*(-z)) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha := hj 1 0 0
  have hb := hi 0 1 0
  have hc := hi 0 0 1
  simp at ha hb hc
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Radius factors may repeat in the rest of a Mayer cluster; the four
distinguished radii can be extracted without assuming those repeats
independent. -/
theorem restProduct (l : List ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ b) :
    0 ≤ l.prod ∧ l.prod ≤ b^l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    obtain ⟨h0,h1⟩ := ih (fun y hy => h y (by simp [hy]))
    rw [List.prod_cons, List.length_cons, pow_succ]
    constructor
    · exact mul_nonneg hx.1 h0
    · calc
        x * xs.prod ≤ b * b^xs.length := mul_le_mul hx.2 h1 h0 hb
        _ = b^xs.length*b := by ring

theorem fourExtraction (r₁ r₂ r₃ r₄ b : ℝ) (l : List ℝ) (hb : 0 ≤ b)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr₃ : 0 ≤ r₃) (hr₄ : 0 ≤ r₄)
    (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ b) :
    r₁*r₂*r₃*r₄*l.prod ≤ r₁*r₂*r₃*r₄*b^l.length := by
  apply mul_le_mul_of_nonneg_left (restProduct l b hb h).2
  exact mul_nonneg (mul_nonneg (mul_nonneg hr₁ hr₂) hr₃) hr₄

#print axioms alternatingBoolean
#print axioms conjI
#print axioms conjJ
#print axioms noInvariantTangent
#print axioms restProduct
#print axioms fourExtraction
end D06Observation134
