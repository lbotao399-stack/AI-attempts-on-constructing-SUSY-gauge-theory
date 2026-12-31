import ActualOldSelectedComponentInheritedRoleProjection432
import ActualChronologicalConnectedFullBank432

/-! Actual inherited E exponent occurrence count is separate
from external markedInput and current output degree. This is
the exact role projection from the literal original selected
physical component. Connected numbered tuple and restore
copies preserve their count; no replacement by card of external
marks or by integrated numerical coefficient. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948
noncomputable section
variable {G E Seed K Optional:Type*}[Fintype G][DecidableEq G]
  [Fintype E][DecidableEq E][DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (D SLog:PathMatrix G G)
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀i j:G,Fintype (D.Path i j):=D.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog):=by
  letI:∀i:G,Fintype (SLog.Path i i):=fun i=>SLog.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable (mult:ActualStageExponentKey D SLog E→ℕ)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)

/-- True selected E-copy key: its original numbered exponent
label is preserved even when its actual output is scalar
or when its external marked subset is empty. -/
def actualOldComponentEKey432(i:Key):Option (Σe:E,Fin (mult (.inl e))):=
  match actualOldComponentInheritedRole432 D SLog mult Bset Kset O i with
  | some (.inl e)=>some e
  | _=>none

def actualOldComponentECount432
    (Q:ActualOldOrderedComponentKeys432 D SLog mult Bset Kset O N M L cutN read c):ℕ:=
  (Q.keys.filterMap (actualOldComponentEKey432 D SLog mult Bset Kset O)).length

theorem actualOldComponentECount_sameCopies432
    (Q:ActualOldOrderedComponentKeys432 D SLog mult Bset Kset O N M L cutN read c):
    actualOldComponentECount432 D SLog mult Bset Kset O N M L cutN read c Q=
      (actualOldComponentOldECopies432 D SLog mult Bset Kset O N M L cutN read c Q).length:=by
  unfold actualOldComponentECount432 actualOldComponentOldECopies432
    actualOldComponentInheritedRoles432
  rw [List.filterMap_filterMap]
  rfl

/-- No accidental duplication of the actual E copy by more
than one selected physical key. -/
theorem actualOldComponentEKey_injectiveSome432
    (i j:Key)(e:Σa:E,Fin (mult (.inl a)))
    (hi:actualOldComponentEKey432 D SLog mult Bset Kset O i=some e)
    (hj:actualOldComponentEKey432 D SLog mult Bset Kset O j=some e):
    i=j:=by
  unfold actualOldComponentEKey432 at hi hj
  split at hi <;> split at hj <;> simp_all
  exact actualOldComponentInheritedRole_injectiveSome432 D SLog mult Bset Kset O i j (.inl e) ‹_› ‹_›

section Connected
variable {Label Ext Out:Type}[Fintype Label][DecidableEq Label]
  [Fintype Ext][LinearOrder Ext][Fintype Out][LinearOrder Out]
variable (Γ:Label→ActualIntegratedFullActivity (Site:=NativeSite M.val)(ExtLabel:=Ext)(Out:=Out))
/-- Each integrated label retains the original E-copy list from
its actual physical component. The proof of same selected
record/Γ identity is a physical source receipt, not guessed
from support equality. Different labels may use different
literal graph completions/physical components. -/
variable (ecopies:Label→List (Σe:E,Fin (mult (.inl e))))

def actualOldFullRegularNumberedECount432 {H:ℕ}
    (a:ActualFullRegularTuple Γ H):ℕ:=
  ∑i:Fin a.1.val,(ecopies (a.2 i).1).length

/-- Numbered tuple copies are literal repetitions, not a set
of label values. This sum is the length of the ordinary
concatenation of the TRUE E-copy lists. No derivative or
coefficient is used to recover roles. -/
theorem actualOldFullRegularNumberedECount_concat432 {H:ℕ}
    (a:ActualFullRegularTuple Γ H):
    actualOldFullRegularNumberedECount432 D SLog mult Γ ecopies a=
      ((List.ofFn fun i:Fin a.1.val=>ecopies (a.2 i).1).flatten).length:=by
  simp [actualOldFullRegularNumberedECount432,List.length_flatten,List.sum_ofFn]

/-- Original restore multiplicity pays each excluded actual
regular log tuple once per its multiplicity, even if it meets
several flagged original components. The count is distinct
from external mark counts. -/
def actualOldFullRestoreNumberedECount432 (F:Finset Label){H:ℕ}
    (mul:actualFullOmittedRegular Γ F (H:=H)→ℕ):ℕ:=
  (∑l:ActualSelectedFlaggedFull Γ F,(ecopies l.1).length)+
  ∑a:actualFullOmittedRegular Γ F (H:=H),
    mul a*actualOldFullRegularNumberedECount432 D SLog mult Γ ecopies a.1

end Connected
end
end Step17Source.Occupied.Marked
