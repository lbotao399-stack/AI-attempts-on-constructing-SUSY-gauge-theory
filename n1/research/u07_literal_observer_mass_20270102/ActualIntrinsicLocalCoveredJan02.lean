import ActualExplicitOriginalPackingCompatibilityJan02

/-! The original covered predicate on the canonical local
sector uses exactly the original selected K support, not
an enlarged graph halo or arbitrary global Kset callback.
Any selected K touching a queried fine site has its
physical parent token in the same true component. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {N M:ℕ+}{K Γ:Type}[DecidableEq K][DecidableEq Γ]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (P:ActualExplicitOriginalPackingJan02 N K)
variable (Ks:Finset K)(component:K→Γ)(c:Γ)
def actualIntrinsicLocalKLabelsJan02:Finset K:=
  Ks.filter (fun k=>component k=c)

variable (L:ℕ)(support:Γ→Finset (NativeSite M.val))
variable (hsep:∀c d,c≠d→Disjoint (support c) (support d))
variable (hK:∀k∈Ks,∀x∈P.original k,
  nativeCenteredParent (m:=M.val) L x∈support (component k))

/-- Exact original support coverage on every genuinely
queried fine site with registered physical parent token.
This proves an omitted outside K can never change this
local covered flag; no globally complete K cover assumed. -/
theorem actualIntrinsicLocalCoveredEqJan02(x:Site N.val)
    (hx:nativeCenteredParent (m:=M.val) L x∈support c):
    actualExplicitOriginalCoveredJan02 P (actualIntrinsicLocalKLabelsJan02 Ks component c) x=
      actualExplicitOriginalCoveredJan02 P Ks x:=by
  classical
  unfold actualExplicitOriginalCoveredJan02
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨k,hk,ha⟩
    exact ⟨k,(Finset.mem_filter.mp hk).1,ha⟩
  · rintro ⟨k,hk,ha⟩
    have hc:component k=c:=by
      by_contra hn
      exact Finset.disjoint_left.mp (hsep _ _ hn) (hK k hk x ha) hx
    exact ⟨k,Finset.mem_filter.mpr ⟨hk,hc⟩,ha⟩
end
end Step17Source.Occupied.Marked
