import ActualKernelReindexCore432

/-! Exact original owner source-group equivalence, separated from
Haar probability and conditional density integrals. -/
noncomputable section
namespace Step17Source.Occupied.Reindex
open Matrix
namespace HeldHaar
abbrev OldSU2 := XuGap.ActualSU2HaarU01.SU2
open XuGap.ActualSU2HaarU01 (mat)

def ownerLink (g : OldSU2) : Paper.SU2 :=
  ⟨mat g,XuGap.ActualSU2HaarU01.mat_mem_special g⟩

def ownerSourceMulEquiv : Paper.SU2 ≃* OldSU2 where
  toFun := sourceLink
  invFun := ownerLink
  left_inv := by intro g; apply Subtype.ext; rfl
  right_inv := by intro g; apply XuGap.ActualSU2HaarU01.mat_injective; rfl
  map_mul' := by intro g h; apply XuGap.ActualSU2HaarU01.mat_injective; rfl

end HeldHaar
end Step17Source.Occupied.Reindex
