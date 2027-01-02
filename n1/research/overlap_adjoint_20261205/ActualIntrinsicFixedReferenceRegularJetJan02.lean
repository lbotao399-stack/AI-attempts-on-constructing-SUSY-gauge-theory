import ActualIntrinsicGroupedRegularReturnJetJan02

/-! Direct one-original-reference realization of the leaf continuation
needed by the actual grouped regular signed jet. The two compilers
have the SAME complete outer sample and original numerical reference.
The fresh fixed-mask continuation compiler still must be built from
the actual local protected numeric source, especially near a Boolean
boundary, not chosen by its jet value. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
  XuGap.ActualCompleteRepairTreeLiftSeamSource
  XuGap.ActualRepairInstructionJoint948 XuGap.ActualRepairInstructionCycleWeight948
  XuGap.ActualStationaryCompleteRawRead944 XuGap.ActualStationaryCompleteRepairSigned944
  XuGap.ActualStationaryCompleteRepairRead944
open scoped BigOperators
variable {N:ℕ+}{m:ℕ}{A B T I J C Aux G X Label Out Site0 Mark:Type*}
 [Fintype A][Nonempty A][Fintype B][Nonempty B][Fintype T]
 [Fintype I][Fintype J][Fintype C][DecidableEq C][Fintype Aux][DecidableEq Aux]
 [Fintype G][Nonempty G][Fintype X][Fintype Out][LinearOrder Out]
 [DecidableEq Site0][Fintype Label][DecidableEq Label][Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Field"=>Config N.val
local notation "Ext"=>CoeffExt (Out:=Out)
variable (treeW:Site m→T→ℝ)(treeUnit:∀s,∑t:T,treeW s t=1)
variable (len:C→ℕ)
local notation "Sample"=>ActualOldReverseWholeRawSample432 m A B T I J
local notation "Compiler"=>Label→Sample→Colours len→(Aux→G)→(X→SU2)→(X→ℝ)→Option Ext
variable (compile:Field→Compiler)(compileFixed:Field→Field→Compiler)
variable (S:Label→ActualIntrinsicEmittedLeafJan02 (N:=N)(Site:=Site0)(Mark:=Mark))
variable (test:Label→Finset Site0)(flags:Field→Finset Site0)

/-- The actual physical direct selected reference vector as used by
the canonical master. -/
def actualIntrinsicPhysicalReferenceValueJan02(U:Field)(l:Label):Ext:=
  actualIntrinsicOptionReferenceVectorJan02
    (fun _:Unit=>U) treeW treeUnit () len (compile U) l

/-- The same complete original reverse reference operator, now on
the genuine fixed local chart at U with trial held coarse W. Its
fixed compiler retains the same original tags, physical samples
and one Used-standardized integral. No replacement law. -/
def actualIntrinsicFixedReferenceValueJan02(U W:Field)(l:Label):Ext:=
  actualIntrinsicOptionReferenceVectorJan02
    (fun _:Unit=>W) treeW treeUnit () len (compileFixed U W) l

/-- Equality at the actual good base follows from the literal
per-sample equality of the local numeric continuation compiler,
not from an assertion of smoothness of the original Option. -/
theorem actualIntrinsicFixedReferenceValueAtBaseJan02(U:Field)(l:Label)
    (h:∀s c a g p,compileFixed U U l s c a g p=compile U l s c a g p):
    actualIntrinsicFixedReferenceValueJan02 treeW treeUnit len compileFixed U U l=
      actualIntrinsicPhysicalReferenceValueJan02 treeW treeUnit len compile U l:=by
  unfold actualIntrinsicFixedReferenceValueJan02 actualIntrinsicPhysicalReferenceValueJan02
    actualIntrinsicOptionReferenceVectorJan02
  apply Finset.sum_congr rfl
  intro o _
  congr 1
  unfold actualIntrinsicOriginalLocalAuxOptionCoeffJan02
  congr 1
  funext s
  congr 1
  funext c a g p
  rw [h]

local notation "v"=>actualIntrinsicPhysicalReferenceValueJan02 treeW treeUnit len compile
local notation "v0"=>actualIntrinsicFixedReferenceValueJan02 treeW treeUnit len compileFixed
local notation "Γ"=>actualIntrinsicPhysicalActivityJan02 S v

/-- Exactly the per-leaf base value receipt consumed by the actual
enlarged regular q/grouped jet source. The input is the actual
per-sample fixed-mask protected equality on Good(Y), with each
leaf's complete own query registry. -/
theorem actualIntrinsicFixedReferenceLeafBaseReceiptJan02
    (U:Field)
    (hCompiler:∀l:Label,ActualGood (flags U)
      (actualEmittedLeafSupportJan02 (Γ U) test l)→
      ∀s c a g p,compileFixed U U l s c a g p=compile U l s c a g p):
    ∀l:Label,ActualGood (flags U)
      (actualEmittedLeafSupportJan02 (Γ U) test l)→v0 U U l=v U l:=by
  intro l hl
  exact actualIntrinsicFixedReferenceValueAtBaseJan02 treeW treeUnit len
    compile compileFixed U l (hCompiler l hl)

end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualIntrinsicFixedReferenceValueAtBaseJan02
#print axioms Step17Source.Occupied.Marked.actualIntrinsicFixedReferenceLeafBaseReceiptJan02
