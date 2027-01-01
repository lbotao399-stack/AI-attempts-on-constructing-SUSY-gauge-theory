import ActualOldUncutPhysicalMNPairCoreUnified432

/-! Actual complete physical coarse Fourier basis kernel and matrix
entry injectivity, no analytic symbol assumption. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "C" => RegisteredFace M.val
abbrev actualOldFullCoarseModeIndex432(M:ℕ+):Type:=HistAlias M.val×HistDoubledTwo×Fin 3
def actualOldFullCoarseBasisMode432(i:actualOldFullCoarseModeIndex432 M):CC C→ℂ:=
  actualOldFullCoarseBasis432 i.1 i.2.1 i.2.2

theorem actualOldDeltaPairFinite432 {A:Type}[Fintype A][DecidableEq A]
    (f g:ℂ)(x y:A):
    (∑i:A,(f*(if x=i then 1 else 0))*star (g*(if y=i then 1 else 0)))=
      if x=y then f*star g else 0:=by
  classical
  by_cases h:x=y
  · subst y
    rw [Finset.sum_eq_single x]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  · simp only [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi:x=i
    · subst i; simp [Ne.symm h]
    · simp [hi]

theorem actualOldFullCoarseBasisKernel432(x y:CC C):
    (∑i:actualOldFullCoarseModeIndex432 M,actualOldFullCoarseBasisMode432 i x*
      star (actualOldFullCoarseBasisMode432 i y))=
      if x=y then (M.val:ℂ)^4 else 0:=by
  classical
  let rx:=registeredDoubledFace x.1.2 x.2.1
  let ry:=registeredDoubledFace y.1.2 y.2.1
  have heq:(x=y)↔x.1.1=y.1.1 ∧ rx=ry ∧ x.2.2=y.2.2:=by
    constructor
    · intro h; subst y; exact ⟨rfl,rfl,rfl⟩
    · intro h
      apply (actualOldCoarseColoredModeEquiv432 M).injective
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  change (∑i:actualOldFullCoarseModeIndex432 M,
      (actualOldNativeDFT432 M i.1 x.1.1*(if rx=i.2.1 then 1 else 0)*(if x.2.2=i.2.2 then 1 else 0))*
      star (actualOldNativeDFT432 M i.1 y.1.1*(if ry=i.2.1 then 1 else 0)*(if y.2.2=i.2.2 then 1 else 0)))=_
  rw [Fintype.sum_prod_type]
  have hShape(a:HistAlias M.val):
      (∑i:HistDoubledTwo×Fin 3,
      (actualOldNativeDFT432 M a x.1.1*(if rx=i.1 then 1 else 0)*(if x.2.2=i.2 then 1 else 0))*
      star (actualOldNativeDFT432 M a y.1.1*(if ry=i.1 then 1 else 0)*(if y.2.2=i.2 then 1 else 0)))=
      if rx=ry ∧ x.2.2=y.2.2 then actualOldNativeDFT432 M a x.1.1*star (actualOldNativeDFT432 M a y.1.1) else 0:=by
    rw [Fintype.sum_prod_type]
    have hColor (i:HistDoubledTwo):
        (∑j:Fin 3,(actualOldNativeDFT432 M a x.1.1*(if rx=i then 1 else 0)*(if x.2.2=j then 1 else 0))*
          star (actualOldNativeDFT432 M a y.1.1*(if ry=i then 1 else 0)*(if y.2.2=j then 1 else 0)))=
        if x.2.2=y.2.2 then
          (actualOldNativeDFT432 M a x.1.1*(if rx=i then 1 else 0))*
            star (actualOldNativeDFT432 M a y.1.1*(if ry=i then 1 else 0)) else 0:=
      actualOldDeltaPairFinite432 _ _ _ _
    simp_rw [hColor]
    by_cases hc:x.2.2=y.2.2
    · simp only [hc,if_true,and_true]
      exact actualOldDeltaPairFinite432 _ _ rx ry
    · simp [hc]
  simp_rw [hShape,heq]
  by_cases hr:rx=ry ∧ x.2.2=y.2.2
  · simp only [hr,if_true,and_true]
    simp_rw [actualOldNativeDFTConj432]
    exact actualOldNativeDFTColumnOrth432 M x.1.1 y.1.1
  · simp [hr]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldFullCoarseBasisKernel432
