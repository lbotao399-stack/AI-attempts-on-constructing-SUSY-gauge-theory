import XuGap.OriginalShortMandatoryGenerator851
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {L M:Type}[Fintype L][DecidableEq L][CommSemiring M]
variable {V:L→Type}[∀ l,Fintype (V l)]
/-- Actual optional label alternatives: none means delete the label
and its tests; some chooses exactly one variant (principal or its
one large-coordinate representative, etc.), with full ordered
payload. There is no repeated selection of the same physical label. -/
def originalShortOptionalPayload851 (F:∀ l,V l→M)(l:L):Option (V l)→M
  | none=>1
  | some a=>F l a
theorem originalShortExclusiveVariants851 (F:∀ l,V l→M):
    (∏ l,(1+∑ a,F l a))=
      ∑ s:∀ l,Option (V l),∏ l,originalShortOptionalPayload851 F l (s l):=by
  classical
  rw [←Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro l _
  simp [Fintype.sum_option,originalShortOptionalPayload851]
/-- The literal compulsory scalar/exterior product multiplies the
one full optional selection, not each independent label or subset. -/
theorem originalShortExclusiveWithRequired851 (B:M)(F:∀ l,V l→M):
    B*(∏ l,(1+∑ a,F l a))=
      ∑ s:∀ l,Option (V l),B*(∏ l,originalShortOptionalPayload851 F l (s l)):=by
  rw [originalShortExclusiveVariants851,Finset.mul_sum]
#print axioms originalShortExclusiveVariants851
#print axioms originalShortExclusiveWithRequired851
end
end XuGap.NativeSchwartz
