import XuGap.CenteredAction

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Parity for the two mutually anticommuting copies
-/

variable {I : Type}

def parity : Acting I :=
  (CliffordAlgebra.involute (Q := (0 : QuadraticForm ℂ (Test I)))).toLinearMap

theorem parity_empty : parity (I := I) 1 = 1 := map_one (CliffordAlgebra.involute)

theorem parity_parity (a : Bra I) : parity (parity a) = a :=
  CliffordAlgebra.involute_involute _

theorem parity_raw (u : Test I) (a : Bra I) :
    parity (raw u a) = -raw u (parity a) := by
  change CliffordAlgebra.involute (a * CliffordAlgebra.ι _ u) = _
  rw [map_mul,CliffordAlgebra.involute_ι,mul_neg]
  rfl

variable [Fintype I]

theorem parity_remove (z : Test I) (a : Bra I) :
    parity (remove z a) = -remove z (parity a) := by
  induction a using CliffordAlgebra.right_induction with
  | algebraMap r =>
    simp only [Algebra.algebraMap_eq_smul_one,map_smul,remove_empty,parity_empty,smul_zero,map_zero,
      neg_zero]
  | add a b ha hb =>
    rw [map_add,map_add,ha,hb,map_add,map_add,neg_add]
  | mul_ι u a h =>
    change parity (remove z (raw u a)) = -remove z (parity (raw u a))
    rw [remove_raw,map_sub,map_smul,parity_raw,h,map_neg,neg_neg,parity_raw,map_neg,neg_neg,
      remove_raw]

theorem parity_centered (C : Matrix I I ℂ) (u : Test I) (a : Bra I) :
    parity (centered C u a) = -centered C u (parity a) := by
  rw [centered_apply,map_add,parity_raw,parity_remove,centered_apply,neg_add]

omit [Fintype I] in
theorem parity_blade {k : ℕ} (f : Fin k → Test I) :
    parity (blade f) = ((-1:ℂ)^k) • blade f := by
  induction k with
  | zero => rw [blade_nil,parity_empty,pow_zero,one_smul]
  | succ k ih =>
    obtain ⟨g,v,rfl⟩ : ∃ (g : Fin k → Test I) (v : Test I), f = Fin.snoc g v :=
      ⟨Fin.init f, f (Fin.last k), (Fin.snoc_init_self f).symm⟩
    rw [blade_snoc,← raw_apply,parity_raw,ih,map_smul,pow_succ,mul_neg_one,neg_smul]

#print axioms XuGap.OriginalMeasure.Occupied.parity_empty
#print axioms XuGap.OriginalMeasure.Occupied.parity_parity
#print axioms XuGap.OriginalMeasure.Occupied.parity_raw
#print axioms XuGap.OriginalMeasure.Occupied.parity_remove
#print axioms XuGap.OriginalMeasure.Occupied.parity_centered
#print axioms XuGap.OriginalMeasure.Occupied.parity_blade

end XuGap.OriginalMeasure.Occupied
