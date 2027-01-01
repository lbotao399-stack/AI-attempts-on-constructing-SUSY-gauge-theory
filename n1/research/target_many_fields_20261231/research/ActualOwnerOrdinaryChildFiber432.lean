import ActualKernelReindex
import OriginalActualPhysicalChildReentry851

/-! Exact physical MID child tree transported through the literal
source/author site reindex. This keeps the original centered parent
and its true cardinality, without counting FINE hard-two gauge sites
as additional spin/field births. No assertion of naive seam-shift
commutation with an unrelated author parent. -/
noncomputable section
namespace Step17Source.Occupied.Reindex
open XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualColumnCountertermReentry851
open Paper

variable (N M : ℕ+) (L : ℕ) (cutN : Paper.Lattice N) (cutM : Paper.Lattice M)

/-- Actual native centered child fiber at the original source root,
transported to literal author coordinates. -/
abbrev OwnerChildFiber (p : Paper.Lattice M) :=
  {x : Paper.Lattice N //
    nativeCenteredParent (m:=M.val) L ((siteEquiv N cutN).symm x) =
      toNativeSite ((siteEquiv M cutM).symm p)}

def ownerChildEquiv (p : Paper.Lattice M) :
    actualChildFiber (n:=N.val) L (toNativeSite ((siteEquiv M cutM).symm p))
      ≃ OwnerChildFiber N M L cutN cutM p where
  toFun x := ⟨siteEquiv N cutN x.val,by simpa using x.property⟩
  invFun x := ⟨(siteEquiv N cutN).symm x.val,x.property⟩
  left_inv := by intro x; apply Subtype.ext; simp
  right_inv := by intro x; apply Subtype.ext; simp

/-- Original actual averaged counterterm producer counts L^4
physical MID preimages, exactly, not (2L)^4 fine gauge links. -/
theorem ownerChildCard (p : Paper.Lattice M) (hL : 0<L)
    (hNM : N.val=L*M.val) :
    Fintype.card (OwnerChildFiber N M L cutN cutM p) = L^4 := by
  rw [←Fintype.card_congr (ownerChildEquiv N M L cutN cutM p)]
  exact actualChildFiberCard L hL hNM (toNativeSite ((siteEquiv M cutM).symm p))

#print axioms ownerChildCard
end Step17Source.Occupied.Reindex
