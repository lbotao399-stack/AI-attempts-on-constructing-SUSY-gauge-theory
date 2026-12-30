import ColorKernel
import QSeam

/-! Each color reads one of three characters of the seam holonomies. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

def effective (A B : Axis → Bool) (c : Sheet) (i : Axis) : Bool :=
  !(charBit (A i) (B i) c)

theorem effective_action (N : Side) (A B : Axis → Bool) (a : Slot) :
    acts (links (N:=N) A B) a (effective A B a.2) := by
  intro x i c
  by_cases wrap : x i = -1
  · simp only [seam,anticut,wrap,if_true,links,hol_entry,mix,effective]
    by_cases ca : c = a
    · subst c
      cases charBit (A i) (B i) a.2 <;> simp
    simp [ca]
  simp only [seam,anticut,if_neg wrap,links,map_one,mix,
    show (1 : UNI Slot).val = 1 from rfl, Matrix.one_apply,one_mul,ite_self]

theorem links_cap (N : Side) (A B : Axis → Bool) :
    PlaqBound matter (links (N:=N) A B) (1/60) :=
  support_cap 0 _ (faces_sym N A B) _ (links_support 0 N A B)

theorem flat_nullity (N : Side) (A B : Axis → Bool)
    (clear : ∀ c, ∃ i, effective A B c i = true) :
    kernelDim (links (N:=N) A B) 0 = 0 :=
  no_kernel _ (links_cap N A B) (fun a => effective A B a.2) (effective_action N A B)
    (fun a => clear a.2)

theorem flat_positive (β : ℝ) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (A B : Axis → Bool) (clear : ∀ c, ∃ i, effective A B c i = true) :
    (partition β (faces A B) e 0).im = 0 ∧ 0 < (partition β (faces A B) e 0).re := by
  have sym := faces_sym N A B
  constructor
  · rw [← partition_eval β _ sym n even,← Polynomial.coeff_zero_eq_eval_zero]
    exact (partition_coeff_nonnegative β _ sym n even e 0).1
  exact (massless_iff β _ sym n even e).mpr
    ⟨_,links_support β N A B,flat_nullity N A B clear⟩

#print axioms effective_action
#print axioms links_cap
#print axioms flat_nullity
#print axioms flat_positive
end Actual1655.EvenFlux
