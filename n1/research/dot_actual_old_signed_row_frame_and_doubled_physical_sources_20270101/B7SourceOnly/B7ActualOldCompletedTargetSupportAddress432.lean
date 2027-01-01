import Paper.Step08
import ActualChronologicalConnectedFullBank432
import B7ActualOldPaperStep08CoverCurrency432

/-! Exact target Hub/Force support address of actual original
outer-completed physical component/returned source labels.
The native output physical support is on Site(More side).
Owner/anchor is the actual supplied original rooted label,
not a canonical min chosen to manufacture covariance.
No numerical exterior/Cipher equivalence or Cost claim.
Source-only. -/
namespace Step17Source.Occupied.Marked
open YM YM.CF YM.CF.Cube YM.CF.Skye YM.CF.Scree
open XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable (n:YM.Lattice.Side)
local notation "M"=>More n
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "S"=>NativeSite M.val
variable {Label ExtLabel Out:Type}[Fintype Label][DecidableEq Label]
  [Fintype ExtLabel][DecidableEq ExtLabel][LinearOrder ExtLabel]
  [Fintype Out][LinearOrder Out]
variable (Γ:Label→ActualIntegratedFullActivity (Site:=S)(ExtLabel:=ExtLabel)(Out:=Out))
variable (root:Label→S)(hRoot:∀l,root l∈(Γ l).X)

/-- Same complete fixed physical X as its target address.
This preserves original owner root, even on flag returns. -/
def actualOldCompletedTargetHub432(l:Label):Hub n:=
  ⟨(root l,(Γ l).X),hRoot l⟩

theorem actualOldCompletedTargetHubSupport432(l:Label):
    (actualOldCompletedTargetHub432 n Γ root hRoot l).val.2=(Γ l).X:=rfl

def actualOldCompletedTargetForce432(l:Label)(hD:(Γ l).D.Nonempty)
    (hDX:(Γ l).D⊆(Γ l).X):Force n:=
  ⟨(actualOldCompletedTargetHub432 n Γ root hRoot l,(Γ l).D),hD,hDX⟩

theorem actualOldCompletedTargetForceSupport432(l:Label)(hD:(Γ l).D.Nonempty)
    (hDX:(Γ l).D⊆(Γ l).X):
    (actualOldCompletedTargetForce432 n Γ root hRoot l hD hDX).val.1.val.2=(Γ l).X∧
    (actualOldCompletedTargetForce432 n Γ root hRoot l hD hDX).val.2=(Γ l).D:=
  ⟨rfl,rfl⟩

theorem actualOldCompletedTargetHubWeight432(p:YM.RG.BudgetPoint)(l:Label)(v:ℝ):
    p.mass (actualOldCompletedTargetHub432 n Γ root hRoot l).val.2 v=
      p.mass (Γ l).X v:=rfl

theorem actualOldCompletedTargetForceWeight432(p:YM.RG.BudgetPoint)(l:Label)
    (hD:(Γ l).D.Nonempty)(hDX:(Γ l).D⊆(Γ l).X)(v:ℝ):
    p.mass (actualOldCompletedTargetForce432 n Γ root hRoot l hD hDX).val.1.val.2 v=
      p.mass (Γ l).X v:=rfl

end
end Step17Source.Occupied.Marked
