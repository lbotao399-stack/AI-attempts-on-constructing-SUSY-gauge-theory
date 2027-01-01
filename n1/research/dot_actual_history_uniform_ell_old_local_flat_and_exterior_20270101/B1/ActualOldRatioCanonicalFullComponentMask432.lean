import ActualOldRatioActualBranchAdmissibleMove432
import ActualOldRatioCanonicalProvenanceOwnerInsert432
import ActualOldLaterProvenanceFullComponentMask432

/-! Actual full provenance mask rebind on the canonical inserted
ratio unit branch. Exact valid-basis chain and length are preserved;
the actual original branch-admissible test is transported by the
physical graph/target/read and genuine whole-site receipts.
No arbitrary post-sample numerical admission. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{G E K Optional Seed Mark Chart:Type}
  [Fintype G][DecidableEq G][Fintype E][DecidableEq E]
  [DecidableEq K][DecidableEq Optional][DecidableEq Seed][Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))]
variable (D SLog:PathMatrix G G)
local instance:Fintype (ActualPostGraphKey D):=by
  letI:∀p q:G,Fintype (D.Path p q):=D.finite
  infer_instance
local instance:Fintype (ActualClosedScalarKey SLog):=by
  letI:∀p:G,Fintype (SLog.Path p p):=fun p=>SLog.finite p p
  infer_instance
local instance:DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance:DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable (mult:ActualStageExponentKey D SLog E→ℕ)
local notation "Role"=>ActualOldComponentInheritedRole432 D SLog mult
local notation "Basis"=>Finset (SignedSlot (Slot N.val))
local notation "Read"=>OldPhysicalRead (N:=N)(M:=M)
variable (roles roles':List Role)(k:ℕ)(hk:k≤roles.length)(hlen:roles'.length=roles.length+1)
variable (W0:ActualOldResolvedWick432 N M Read)
variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart))
local notation "Assign" A C=>ActualOldLaterInheritedWickAssignment432 W0 A C
variable (B:Finset Seed)(Ks:Finset K)(O O':Finset Optional)
local notation "S"=>actualOccupiedSelectedBank mult B Ks O
local notation "S'"=>actualOccupiedSelectedBank mult B Ks O'
local notation "Key"=>ActualSelectedGasKey S
local notation "Key'"=>ActualSelectedGasKey S'
local notation "Table"=>ActualOldLaterRegisteredBranchTable432 (N:=N)(M:=M) D SLog mult B Ks O
local notation "Table'"=>ActualOldLaterRegisteredBranchTable432 (N:=N)(M:=M) D SLog mult B Ks O'
variable (L:ℕ)(cut:Paper.Lattice N)
variable (table:Finset Mark→List (Finset Mark×Finset Mark)→Fin Lw.count→
  ∀A C:Basis,Assign A C→List(Basis×Basis)→Table)
variable (table':Finset Mark→List (Finset Mark×Finset Mark)→Fin Lw.count→
  ∀A C:Basis,Assign A C→List(Basis×Basis)→Table')
variable (u:Key)(u':Key')(target:Finset Key)(target':Finset Key')
variable (support:Finset(NativeSite M.val))(reads:Finset Read)
variable (I:Finset Mark)(cs:List(Finset Mark×Finset Mark))
variable (j:Fin Lw.count)(A C:Basis)(d:Assign A C)
variable (bs:List(Basis×Basis))(hbs:bs.length=roles.length)
local notation "bs'"=>actualOldRatioInsertUnitBasis432 k A bs
local notation "cs'"=>actualOldRatioInsertUnitExternal432 k I cs
variable (hBranch:actualOldLaterBranchAdmissible432 D SLog mult B Ks O L cut u target support reads
      (table I cs j A C d bs)↔
    actualOldLaterBranchAdmissible432 D SLog mult B Ks O' L cut u' target' support reads
      (table' I cs' j A C d bs'))

theorem actualOldRatioCanonicalFullComponentMask432:
    actualOldLaterProvenanceFullComponentMask432 D SLog mult roles W0 Lw B Ks O L cut
      table u target support reads I cs j A C d bs=
    actualOldLaterProvenanceFullComponentMask432 D SLog mult roles' W0 Lw B Ks O' L cut
      table' u' target' support reads I cs' j A C d bs':=by
  classical
  have hbs':bs'.length=roles'.length:=by
    rw [actualOldRatioUnitBasisInsertLength432 k A bs (hbs.symm ▸ hk),hbs,hlen]
  have hv:=actualOldRatioValidBasisInsertIff432 A bs k (hbs.symm ▸ hk)
  unfold actualOldLaterProvenanceFullComponentMask432
  simp [hbs,hbs',hv,←hBranch]

end
end Step17Source.Occupied.Marked
