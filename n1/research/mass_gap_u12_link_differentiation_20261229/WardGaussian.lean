import XuGap.WardDerivative
import XuGap.WardGaugeMatrix
import XuGap.PairRecurrence
import XuGap.ExteriorGaussian

/-!
# The counted law for the actual finite Gaussian

The coefficient of each ordered pair in the insertion is one half
of the corresponding matrix entry. Reindex both positions by the
original slot order before using the proved finite-measure recurrence.
-/

noncomputable section
open scoped Matrix BigOperators
open Finset XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

variable {I : Type}

theorem even_pair (u v : Test I) (x : Bra I) :
    (gen u * gen v) * x = x * (gen u * gen v) := by
  have swap (a b : Test I) : gen a * gen b = -(gen b * gen a) := by
    simpa only [raw_apply,one_mul] using raw_anti a b (1 : Bra I)
  have pass (w : Test I) : gen u * gen v * gen w = gen w * (gen u * gen v) := by
    rw [mul_assoc,swap v w,mul_neg,← mul_assoc,swap u w,neg_mul,neg_neg,mul_assoc]
  induction x using CliffordAlgebra.right_induction with
  | algebraMap c => exact (Algebra.commutes c _).symm
  | add a b h t => rw [mul_add,add_mul,h,t]
  | mul_ι w a h =>
    change (gen u * gen v) * (a * gen w) = a * gen w * (gen u * gen v)
    rw [← mul_assoc,h,mul_assoc a,pass,mul_assoc a]

theorem axis_expand [Fintype I] [DecidableEq I] (f : Test I) :
    ∑ i, f i • axis i = f := by
  funext j
  simp [sum_apply,axis,Pi.single_apply]

variable {n k : ℕ} [NeZero n]
attribute [local instance] slot_nonzero

def addPair (e : Slot n × Slot n) (x : Bra (Slot n)) : Bra (Slot n) :=
  x * (gen (axis e.1) * gen (axis e.2))

omit [NeZero n] in
theorem axis_order (i : Fin (slotCount n)) :
    orderRow (axis ((slotOrder n).symm i)) = basisRow i := by
  funext j
  simp [orderRow,axis,Pi.single_apply,basisRow,eq_comm]

theorem sum_axis (A : Op n) (x : Bra (Slot n)) (i : Slot n) :
    (∑ j, A i j * gaussian A (addPair (i,j) x)) =
      gaussian A (x * gen (axis i) * gen (A i)) := by
  have e : gen (A i) = ∑ j, A i j • gen (axis j) := by
    unfold gen
    conv => lhs; rw [← axis_expand (A i)]
    rw [map_sum]
    simp only [map_smul]
  rw [e,mul_sum,map_sum]
  simp only [Algebra.mul_smul_comm,map_smul,smul_eq_mul,addPair,mul_assoc]

theorem gaussian_restore (A : Op n) (h : Skew (orderedMatrix A)) (f : Fin k → Test (Slot n)) :
    (∑ e : Slot n × Slot n, A e.1 e.2 * gaussian A (addPair e (blade f))) =
      ((slotCount n:ℂ) - k) * gaussian A (blade f) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_axis]
  rw [← Equiv.sum_comp (slotOrder n).symm,gaussian_blade A f,
    ← restore_pair (orderedMatrix A) (orderRows f) h]
  apply sum_congr rfl
  intro i _
  rw [← blade_append,gaussian_blade]
  change orderedWord _ _ _ (orderRows (extendTest f _ _)) = _
  rw [ordered_extend,axis_order]
  rfl

theorem gaussian_top (f : Fin (slotCount n) → Test (Slot n)) (A B : Op n) :
    gaussian A (blade f) = gaussian B (blade f) := by
  have h : slotCount n + 2*0 = slotCount n := by omega
  rw [gaussian_blade,gaussian_blade,ordered_balance _ _ h,ordered_balance _ _ h]
  simp only [alternate,integrand,pairs,univ_eq_empty,prod_empty]

def gaussianLaw (n : ℕ) [NeZero n] : PairLaw (Slot n × Slot n) (Op n) (Bra (Slot n)) where
  dimension := slotCount n
  valid := fun A => Skew (orderedMatrix A)
  homogeneous := fun k x => ∃ f : Fin k → Test (Slot n), x = blade f
  entry := fun A e => A e.1 e.2
  put := addPair
  read := fun A x => gaussian A x
  raise := by
    rintro k x ⟨f,rfl⟩ e
    refine ⟨extendTest f (axis e.1) (axis e.2),?_⟩
    change blade f * (gen (axis e.1) * gen (axis e.2)) =
      blade (Fin.addCases f ![axis e.1,axis e.2])
    rw [blade_append,mul_assoc]
  commute := by
    intro i j x
    simp only [addPair,mul_assoc x]
    rw [even_pair (axis j.1) (axis j.2)]
  top := by
    rintro k x ⟨f,rfl⟩ hk A B
    subst k
    exact gaussian_top f A B
  above := by
    rintro k x ⟨f,rfl⟩ hk A
    rw [gaussian_blade]
    exact word_empty_degree _ _ (by omega)
  restore := by
    rintro k x ⟨f,rfl⟩ A h
    exact gaussian_restore A h f

#print axioms XuGap.Measured.even_pair
#print axioms XuGap.Measured.axis_expand
#print axioms XuGap.Measured.addPair
#print axioms XuGap.Measured.axis_order
#print axioms XuGap.Measured.sum_axis
#print axioms XuGap.Measured.gaussian_restore
#print axioms XuGap.Measured.gaussian_top
#print axioms XuGap.Measured.gaussianLaw

end XuGap.Measured
