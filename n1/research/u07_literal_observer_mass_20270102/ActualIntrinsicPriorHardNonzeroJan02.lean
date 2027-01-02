import ActualIntrinsicHardHoldInsertionJan02
import ActualOldInheritedChosenBasisProvenance432
import ActualOldOccupiedInheritedGuardedPrior432

/-! Actual selected inherited exterior product cannot survive
a zero original E or K input hard protector. This uses the
literal numbered chosen provenance coefficient, preserving the
Koszul factors and collisions. No replacement by a positive
or summed exterior product. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis"=>Finset (SignedSlot (Slot N.val))
local notation "Ext"=>OldInheritedExt432 N.val

theorem actualOldOccupiedESelectedHardZeroJan02
    (v:ActualOldOccupiedEVariant432)(good:Bool)(int:ℝ)(F:Ext):
    actualOldOccupiedESelected432 v good 0 int F=0:=by
  cases v <;> simp [actualOldOccupiedESelected432,actualOldOccupiedERaw432,
    actualOldOccupiedEPrincipal432]

/-- Zero at ANY original numbered inherited source annihilates
the literal chosen coefficient, even when it occurs at an
empty first-basis or empty external mark. No per-component
absolute sign assumption. -/
theorem actualOldChosenProvenanceHasZeroRoleJan02
    (odd:Mark→Bool)(w:List (Finset Mark→Ext))
    (F:Finset Mark→Ext)(hF:F∈w)(hz:∀I,F I=0)
    (S:Finset Mark)(cs:List (Finset Mark×Finset Mark))
    (A:Basis)(bs:List (Basis×Basis)):
    actualOldInheritedChosenProvenance432 odd w S cs A bs=0:=by
  induction w generalizing S cs A bs with
  | nil=>simp at hF
  | cons G w ih=>
    cases cs with
    | nil=>rfl
    | cons ij cs=>
      cases bs with
      | nil=>rfl
      | cons bc bs=>
        unfold actualOldInheritedChosenProvenance432
        split
        · rcases List.mem_cons.mp hF with h|h
          · subst G
            rw [hz]
            simp
          · rw [ih h ij.2 cs bc.2 bs]
            simp
        · rfl

variable {E K Optional:Type}{mult:E→ℕ}
local notation "Prior"=>ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=mult)
local notation "Copy"=>Σe:E,Fin(mult e)
variable (T:Prior)(R:ActualOldOccupiedPriorGuard432 (E:=E)(K:=K)(mult:=mult))

theorem actualOldGuardedEHardZeroJan02(c:Copy)(h:R.hardE c=0):
    ∀I,(actualOldOccupiedGuardedPrior432 T R).oldE c I=0:=by
  intro I
  unfold actualOldOccupiedGuardedPrior432
  rw [h]
  exact actualOldOccupiedESelectedHardZeroJan02 _ _ _ _

theorem actualOldGuardedKHardZeroJan02(k:K)(h:R.hardK k=0):
    ∀I,(actualOldOccupiedGuardedPrior432 T R).oldK k I=0:=by
  intro I
  simp [actualOldOccupiedGuardedPrior432,h]

/-- Every true prior E role in the selected numbered list
must have its own actual nonzero hard product whenever the
original chosen provenance is nonzero. No assumed positivity
or external mark restriction. -/
theorem actualOldChosenProvenanceGuardedEHardNonzeroJan02
    (odd:Mark→Bool)(w:List (Finset Mark→Ext))(c:Copy)
    (hmem:(actualOldOccupiedGuardedPrior432 T R).oldE c∈w)
    (S:Finset Mark)(cs:List (Finset Mark×Finset Mark))(A:Basis)(bs:List (Basis×Basis))
    (hn:actualOldInheritedChosenProvenance432 odd w S cs A bs≠0):
    R.hardE c≠0:=by
  intro h
  exact hn (actualOldChosenProvenanceHasZeroRoleJan02 odd w _ hmem
    (actualOldGuardedEHardZeroJan02 T R c h) S cs A bs)

theorem actualOldChosenProvenanceGuardedKHardNonzeroJan02
    (odd:Mark→Bool)(w:List (Finset Mark→Ext))(k:K)
    (hmem:(actualOldOccupiedGuardedPrior432 T R).oldK k∈w)
    (S:Finset Mark)(cs:List (Finset Mark×Finset Mark))(A:Basis)(bs:List (Basis×Basis))
    (hn:actualOldInheritedChosenProvenance432 odd w S cs A bs≠0):
    R.hardK k≠0:=by
  intro h
  exact hn (actualOldChosenProvenanceHasZeroRoleJan02 odd w _ hmem
    (actualOldGuardedKHardZeroJan02 T R k h) S cs A bs)

end
end Step17Source.Occupied.Marked
