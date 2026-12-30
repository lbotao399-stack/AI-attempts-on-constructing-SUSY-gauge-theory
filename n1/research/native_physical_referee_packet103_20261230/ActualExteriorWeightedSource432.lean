import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
noncomputable section
open scoped BigOperators
namespace ActualExteriorWeightedSource432
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev A := Finset I → ℂ

/-- Literal complete exterior monomial coefficient norm from the
original excitation list, including every ordered occupied particle
or hole slot. Each basis monomial's weight is h^its actual degree. -/
def wnorm (h : ℝ) (a : A (I:=I)) : ℝ := ∑ s, ‖a s‖*h^s.card

/-- Exterior product in a fixed ordered monomial basis. Sigma carries
the true ordering sign (norm one for disjoint lists). Shared slots
give zero by exact CAR exterior multiplication. -/
def extProd (σ : Finset I→Finset I→ℂ)
    (a b : A (I:=I)) (s : Finset I) : ℂ :=
  ∑ x:Finset I,∑ y:Finset I,
    if Disjoint x y ∧ x∪y=s then σ x y * a x * b y else 0

omit [DecidableEq I] in
theorem wnorm_nonneg (h : ℝ) (hh : 0≤h) (a : A (I:=I)) :
    0≤wnorm h a := Finset.sum_nonneg (fun _ _=>mul_nonneg (norm_nonneg _) (pow_nonneg hh _))

/-- Genuine coefficient convolution bound on the exact finite ordered
exterior algebra. No aggregate coefficient norm of the product is
an input. -/
theorem extProd_wnorm (σ : Finset I→Finset I→ℂ) (h : ℝ)
    (hh : 0≤h) (hσ : ∀ x y,Disjoint x y→‖σ x y‖≤1)
    (a b : A (I:=I)) :
    wnorm h (extProd σ a b) ≤ wnorm h a * wnorm h b := by
  let cost := fun s x y : Finset I =>
    if Disjoint x y ∧ x∪y=s then (‖a x‖*‖b y‖)*h^s.card else 0
  have hcost_nonneg : ∀ s x y, 0≤cost s x y := by
    intro s x y
    dsimp [cost]
    split_ifs
    · positivity
    · exact le_rfl
  have hterm (s x y : Finset I) :
      ‖(if Disjoint x y ∧ x∪y=s then σ x y * a x * b y else 0)‖ * h^s.card ≤ cost s x y := by
    dsimp [cost]
    split_ifs with hx
    · rw [norm_mul,norm_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hh _)
      calc
        _≤(1*‖a x‖)*‖b y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hσ x y hx.1) (norm_nonneg _)) (norm_nonneg _)
        _=_:=by ring
    · simp
  have hrow (s : Finset I) : ‖extProd σ a b s‖*h^s.card≤∑ x:Finset I,∑ y:Finset I,cost s x y := by
    unfold extProd
    calc
      _≤(∑ x:Finset I,∑ y:Finset I,
        ‖(if Disjoint x y ∧ x∪y=s then σ x y*a x*b y else 0)‖)*h^s.card :=
        mul_le_mul_of_nonneg_right
          ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _=>norm_sum_le _ _)))
          (pow_nonneg hh _)
      _=∑ x:Finset I,∑ y:Finset I,
         ‖(if Disjoint x y ∧ x∪y=s then σ x y*a x*b y else 0)‖*h^s.card := by
        simp_rw [Finset.sum_mul]
      _≤_:=Finset.sum_le_sum (fun x _=>Finset.sum_le_sum (fun y _=>hterm s x y))
  have hsum (x y : Finset I) :
      (∑ s:Finset I,cost s x y) ≤ (‖a x‖*h^x.card)*(‖b y‖*h^y.card) := by
    by_cases hd : Disjoint x y
    · have he : (∑ s:Finset I,cost s x y) =
        (‖a x‖*‖b y‖)*h^(x∪y).card := by
        dsimp [cost]
        simp only [hd,true_and]
        rw [Finset.sum_ite_eq]
        simp
      rw [he,Finset.card_union_of_disjoint hd,pow_add]
      exact le_of_eq (by ring)
    · simp [cost,hd]
      positivity
  unfold wnorm
  calc
    _≤∑ s:Finset I,∑ x:Finset I,∑ y:Finset I,cost s x y :=
      Finset.sum_le_sum (fun s _=>hrow s)
    _=∑ x:Finset I,∑ y:Finset I,∑ s:Finset I,cost s x y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _≤∑ x:Finset I,∑ y:Finset I,(‖a x‖*h^x.card)*(‖b y‖*h^y.card) :=
      Finset.sum_le_sum (fun x _=>Finset.sum_le_sum (fun y _=>hsum x y))
    _=_:=by rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]

end ActualExteriorWeightedSource432
#print axioms ActualExteriorWeightedSource432.wnorm_nonneg
#print axioms ActualExteriorWeightedSource432.extProd_wnorm

