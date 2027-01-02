import Step05ActualNativeFiniteWindowSum432
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Exact two-period common finite read product: a complete physical
matrix multiplication on each period is split into the common
registered window plus its true exterior, not a shortest lift.
This is the algebra for the original CᵀC and L0ᵀL0 kernels. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
variable {I J R S P Q W:Type}[Fintype I][Fintype J][Fintype W]
variable [DecidableEq I][DecidableEq J]
theorem rawTopNativeCrossWindowProductEntry432
    (A:Matrix R I ℝ)(B:Matrix I P ℝ)(C:Matrix S J ℝ)(D:Matrix J Q ℝ)
    (e:W↪I)(f:W↪J)(x:R)(y:P)(x':S)(y':Q):
    (A*B) x y-(C*D) x' y'=
      (∑w:W,(A x (e w)-C x' (f w))*B (e w) y)+
      (∑w:W,C x' (f w)*(B (e w) y-D (f w) y'))+
      (∑i∈(Finset.univ:Finset I)\(Finset.univ.image e),A x i*B i y)-
      (∑j∈(Finset.univ:Finset J)\(Finset.univ.image f),C x' j*D j y'):=by
  classical
  have hA:(A*B) x y=(∑w:W,A x (e w)*B (e w) y)+
      (∑i∈(Finset.univ:Finset I)\(Finset.univ.image e),A x i*B i y):=by
    rw [Matrix.mul_apply]
    exact rawTopNativeFiniteWindowSplit432 e (fun i=>A x i*B i y)
  have hC:(C*D) x' y'=(∑w:W,C x' (f w)*D (f w) y')+
      (∑j∈(Finset.univ:Finset J)\(Finset.univ.image f),C x' j*D j y'):=by
    rw [Matrix.mul_apply]
    exact rawTopNativeFiniteWindowSplit432 f (fun j=>C x' j*D j y')
  rw [hA,hC]
  simp_rw [sub_mul,mul_sub,Finset.sum_sub_distrib]
  ring

theorem rawTopNativeCrossWindowProductEntryPrice432
    (A:Matrix R I ℝ)(B:Matrix I P ℝ)(C:Matrix S J ℝ)(D:Matrix J Q ℝ)
    (e:W↪I)(f:W↪J)(x:R)(y:P)(x':S)(y':Q)(KA KB E₁ E₂ t₁ t₂:ℝ)
    (hB:∑i:I,|B i y|≤KB)(hC:∑j:J,|C x' j|≤KA)
    (hA:∑i:I,|A x i|≤KA)(hD:∑j:J,|D j y'|≤KB)
    (hE₁:∀w:W,|A x (e w)-C x' (f w)|≤E₁)
    (hE₂:∀w:W,|B (e w) y-D (f w) y'|≤E₂)
    (hT₁:∀i∈(Finset.univ:Finset I)\(Finset.univ.image e),|A x i|≤t₁)
    (hT₂:∀j∈(Finset.univ:Finset J)\(Finset.univ.image f),|D j y'|≤t₂)
    (h0:0≤E₁)(h1:0≤E₂)(h2:0≤t₁)(h3:0≤t₂):
    |(A*B) x y-(C*D) x' y'|≤KB*(E₁+t₁)+KA*(E₂+t₂):=by
  classical
  have hBI:∑w:W,|B (e w) y|≤KB:=by
    exact (rawTopNativeFiniteWindowSubsum432 e (fun i=>|B i y|) (fun _=>abs_nonneg _)).trans hB
  have hCI:∑w:W,|C x' (f w)|≤KA:=by
    exact (rawTopNativeFiniteWindowSubsum432 f (fun j=>|C x' j|) (fun _=>abs_nonneg _)).trans hC
  have h1':|(∑w:W,(A x (e w)-C x' (f w))*B (e w) y)|≤E₁*KB:=by
    calc
      _≤∑w:W,E₁*|B (e w) y|:=by
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun w _=>?_ )
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hE₁ w) (abs_nonneg _)
      _≤_:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left hBI h0
  have h2':|(∑w:W,C x' (f w)*(B (e w) y-D (f w) y'))|≤KA*E₂:=by
    calc
      _≤∑w:W,|C x' (f w)| *E₂:=by
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun w _=>?_ )
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hE₂ w) (abs_nonneg _)
      _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hCI h1
  have h3':|(∑i∈(Finset.univ:Finset I)\(Finset.univ.image e),A x i*B i y)|≤t₁*KB:=by
    calc
      _≤∑i∈(Finset.univ:Finset I)\(Finset.univ.image e),t₁*|B i y|:=by
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi=>?_ )
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hT₁ i hi) (abs_nonneg _)
      _≤_:=by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun _ _ _=>abs_nonneg _)).trans hB) h2
  have h4':|(∑j∈(Finset.univ:Finset J)\(Finset.univ.image f),C x' j*D j y')|≤KA*t₂:=by
    calc
      _≤∑j∈(Finset.univ:Finset J)\(Finset.univ.image f),|C x' j| *t₂:=by
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j hj=>?_ )
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hT₂ j hj) (abs_nonneg _)
      _≤_:=by
        rw [←Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun _ _ _=>abs_nonneg _)).trans hC) h3
  rw [rawTopNativeCrossWindowProductEntry432 A B C D e f x y x' y']
  calc
    _≤|(∑w:W,(A x (e w)-C x' (f w))*B (e w) y)|+
       |(∑w:W,C x' (f w)*(B (e w) y-D (f w) y'))|+
       |(∑i∈(Finset.univ:Finset I)\(Finset.univ.image e),A x i*B i y)|+
       |(∑j∈(Finset.univ:Finset J)\(Finset.univ.image f),C x' j*D j y')|:=by
         rw [sub_eq_add_neg]
         exact (abs_add_le ..).trans (by rw [abs_neg];gcongr;exact (abs_add_le ..).trans (by gcongr;exact abs_add_le ..))
    _≤_:=by linarith
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossWindowProductEntry432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossWindowProductEntryPrice432
