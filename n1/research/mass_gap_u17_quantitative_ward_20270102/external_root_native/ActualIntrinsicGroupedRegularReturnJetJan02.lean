import ActualIntrinsicEmittedShortScalarResplitJan02
import ActualHistoricalRegularPhysicalJetCapJan02
import ActualHistoricalEAnchorWeightedRootJan02

/-! Actual grouped regular return derivative chart. Keep the
literal static leaf shape, ordered original second-log tuple and
old X-based Ursell. The output grouping uses the already enlarged
Y only after the graph. The scalar is the actual PHYSICAL identity
read, with external marks unchanged. A local fixed-mask numeric
continuation of each integrated leaf is still supplied by the
same actual protected reference compiler; never differentiate
the Boolean Option or insert arbitrary extra q coefficients.
Source-only, no native replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFlaggedCorrectionOwner851
  XuGap.ActualExteriorCoefficientRead851 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable {N:ℕ+}{Site0 Label Mark Out E:Type*}
 [DecidableEq Site0][Fintype Label][DecidableEq Label]
 [Fintype Mark][LinearOrder Mark][Fintype Out][LinearOrder Out]
 [DecidableEq E]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Field"=>Config N.val
local notation "Ext"=>CoeffExt (Out:=Out)
local notation "Bank"=>ExternalBank (ExtLabel:=Mark)(Out:=Out)
local notation "Dir"=>Link N.val→Fin 3→ℝ
variable (S:Label→ActualIntrinsicEmittedLeafJan02 (N:=N)(Site:=Site0)(Mark:=Mark))
variable (v:Field→Label→Ext)(test:Label→Finset Site0)
variable (flags:Field→Finset Site0)(identity:Field)(odd:Mark→Bool){H:ℕ}
local notation "Γ"=>actualIntrinsicPhysicalActivityJan02 S v
local notation "Tuple"=>ActualFullRegularTuple (Γ identity) H

/-- v0 U W is the direct same selected numerical source extension
at actual base U, evaluated at trial W: the genuine local
fixed-row formula, protected held-Haar change and same Used
integral defined by the current compiler. Its *shape* cannot
vary with W. No numerical callback for a whole q is used. -/
variable (v0:Field→Field→Label→Ext)
local notation "Γ0" U=>actualIntrinsicPhysicalActivityJan02 S (v0 U)
local notation "Y" a=>actualEmittedRegularSupportJan02 (Γ identity) test a

def actualIntrinsicFixedRegularTupleBankJan02(U W:Field)(a:Tuple):Bank:=
  actualFullRegularTupleBank (Γ0 U W) odd a

/-- Scalar is the true original identity-field connected coefficient,
not the extension's value at a different chart or an external scalar
read. It is independent of the base/direction and is subtracted once. -/
def actualIntrinsicActualRegularIdentityScalarJan02
    (short:Tuple→Bool)(a:Tuple)(I:Finset Mark):ℂ:=
  if short a then actualOutputCoefficient ∅
    (actualFullRegularTupleBank (Γ identity) odd a I) else 0

def actualIntrinsicFixedRegularReturnJan02
    (short:Tuple→Bool)(U W:Field)(a:Tuple)(I:Finset Mark):Ext:=
  actualIntrinsicFixedRegularTupleBankJan02 S v v0 identity odd U W a I-
    algebraMap ℂ _ (actualIntrinsicActualRegularIdentityScalarJan02 S v identity odd short a I)

/-- Good(Y) contains every constituent's enlarged local queried
support. Thus the same physical local formula can be read without
its external output mask at the base, using the *same leaf*;
static original graph shape is definitionally independent of v0. -/
theorem actualIntrinsicRegularTupleGoodLeafJan02
    (a:Tuple)(U:Field)(h:ActualGood (flags U) (Y a))(i:Fin a.1.val):
    ActualGood (flags U)
      (actualEmittedLeafSupportJan02 (Γ identity) test (a.2 i).1):=by
  unfold ActualGood at *
  apply Disjoint.mono_right _ h
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩

theorem actualIntrinsicFixedRegularTupleAtBaseJan02
    (U:Field)(a:Tuple)(h:ActualGood (flags U) (Y a))
    (hLeaf:∀l:Label,ActualGood (flags U)
      (actualEmittedLeafSupportJan02 (Γ identity) test l)→
      v0 U U l=v U l):
    actualIntrinsicFixedRegularTupleBankJan02 S v v0 identity odd U U a=
      actualFullRegularTupleBank (Γ U) odd a:=by
  unfold actualIntrinsicFixedRegularTupleBankJan02
  apply actualCrossRegularTupleBankJan02
  · rfl
  · intro i
    rfl
  · intro i
    unfold ActualIntegratedFullActivity.bank
    simp [actualIntrinsicPhysicalActivityJan02,ActualIntegratedFullActivity.labels,
      hLeaf _ (actualIntrinsicRegularTupleGoodLeafJan02 S v test flags identity a U h i)]

/-- Actual unmasked returned coefficient equals the original
scalar-subtracted return on its enlarged good domain at the
base. The forced scalar correction stays on the K branch. -/
theorem actualIntrinsicFixedRegularReturnAtBaseJan02
    (short:Tuple→Bool)(U:Field)(a:Tuple)(h:ActualGood (flags U) (Y a))
    (hi:ActualGood (flags identity) (Y a))(I:Finset Mark)
    (hLeaf:∀l:Label,ActualGood (flags U)
      (actualEmittedLeafSupportJan02 (Γ identity) test l)→
      v0 U U l=v U l):
    actualIntrinsicFixedRegularReturnJan02 S v v0 identity odd short U U a I=
      actualChronologicalShortRegularReturn flags (Y a) identity hi
        (fun W _=>actualFullRegularTupleBank (Γ W) odd a)
        (short a) U I:=by
  rw [actualIntrinsicFixedRegularReturnJan02,
    actualIntrinsicFixedRegularTupleAtBaseJan02 S v test flags identity odd v0 U a h hLeaf]
  unfold actualChronologicalShortRegularReturn actualChronologicalEmittedScalar
    actualOwnShortScalar actualIntrinsicActualRegularIdentityScalarJan02
  rw [if_pos h]

/-- Group the original numbered list of regular tuples by their
actual emitted E key (support Y, anchor, etc.). Preserve list
multiplicities and all exterior signs. A local extension is
evaluated on each actual constituent activity BEFORE the true
connected tuple computation and scalar extraction, not by
assigning an arbitrary q derivative price. -/
variable (qs:List Tuple)(emission:Tuple→E)(short:Tuple→Bool)
variable (support:E→Finset Site0)
def actualIntrinsicFixedGroupedRegularCoefficientJan02
    (U W:Field)(e:E)(I:Finset Mark)(B:Finset Out):ℂ:=
  ((qs.filter (fun a=>decide (emission a=e))).map (fun a=>
    actualOutputCoefficient B
      (actualIntrinsicFixedRegularReturnJan02 S v v0 identity odd short U W a I))).sum

def actualIntrinsicActualGroupedRegularCoefficientJan02
    (U:Field)(e:E)(I:Finset Mark)(B:Finset Out)
    (hi:∀a:Tuple,ActualGood (flags identity) (Y a)):ℂ:=
  ((qs.filter (fun a=>decide (emission a=e))).map (fun a=>
    actualOutputCoefficient B
      (actualChronologicalShortRegularReturn flags (Y a) identity (hi a)
        (fun W _=>actualFullRegularTupleBank (Γ W) odd a) (short a) U I))).sum

theorem actualIntrinsicFixedGroupedRegularAtBaseJan02
    (U:Field)(e:E)(I:Finset Mark)(B:Finset Out)
    (hi:∀a:Tuple,ActualGood (flags identity) (Y a))
    (hY:∀a∈qs,Y a=support (emission a))
    (h:ActualGood (flags U) (support e))
    (hLeaf:∀l:Label,ActualGood (flags U)
      (actualEmittedLeafSupportJan02 (Γ identity) test l)→
      v0 U U l=v U l):
    actualIntrinsicFixedGroupedRegularCoefficientJan02 S v v0 identity odd
      qs emission short U U e I B=
    actualIntrinsicActualGroupedRegularCoefficientJan02 S v test flags identity odd
      qs emission short U e I B hi:=by
  unfold actualIntrinsicFixedGroupedRegularCoefficientJan02
    actualIntrinsicActualGroupedRegularCoefficientJan02
  congr 1
  apply List.map_congr_left
  intro a ha
  have hm:=List.mem_filter.mp ha
  have he:emission a=e:=of_decide_eq_true hm.2
  have hy:ActualGood (flags U) (Y a):=by rw [hY a hm.1,he];exact h
  rw [actualIntrinsicFixedRegularReturnAtBaseJan02 S v test flags identity odd
    v0 short U a hy (hi a) I hLeaf]

/-- Original E measurement: complete SIGNED grouped q coefficient
first, then physical ordered left jets, then absolute/sup. U is
an actual evaluation point on good(Y); the chosen continuation
is the genuine same fixed-mask chart based at U. External I
is unchanged and is not a physical derivative direction. -/
variable (anchor:E→Site N.val)(t:ℝ)
def actualIntrinsicGroupedRegularJetValuesJan02(e:E)(I:Finset Mark)(B:Finset Out):Set ℝ:=
  insert 0 {x|∃U:Field,ActualGood (flags U) (support e)∧
    ∃ds:List Dir,ds.length≤6∧
      (∀d∈ds,actualHistoricalPhysicalDirectionAllowedJan02 t (anchor e) d)∧
      x=‖actualHistoricalOrderedLeftJetJan02
        (fun W=>actualIntrinsicFixedGroupedRegularCoefficientJan02
          S v v0 identity odd qs emission short U W e I B) ds U‖}

def actualIntrinsicGroupedRegularJetCapJan02(e:E)(I:Finset Mark)(B:Finset Out):ℝ:=
  sSup (actualIntrinsicGroupedRegularJetValuesJan02 S v test flags identity odd
    v0 qs emission short support anchor t e I B)

theorem actualIntrinsicGroupedRegularJetCapValueJan02
    (U:Field)(e:E)(I:Finset Mark)(B:Finset Out)
    (hi:∀a:Tuple,ActualGood (flags identity) (Y a))
    (hY:∀a∈qs,Y a=support (emission a))
    (h:ActualGood (flags U) (support e))
    (hLeaf:∀l:Label,ActualGood (flags U)
      (actualEmittedLeafSupportJan02 (Γ identity) test l)→
      v0 U U l=v U l)
    (hBound:BddAbove (actualIntrinsicGroupedRegularJetValuesJan02 S v test flags
      identity odd v0 qs emission short support anchor t e I B)):
    ‖actualIntrinsicActualGroupedRegularCoefficientJan02 S v test flags identity odd
      qs emission short U e I B hi‖≤
      actualIntrinsicGroupedRegularJetCapJan02 S v test flags identity odd
        v0 qs emission short support anchor t e I B:=by
  unfold actualIntrinsicGroupedRegularJetCapJan02
  apply le_csSup hBound
  apply Set.mem_insert_of_mem
  refine ⟨U,h,[],by simp,by simp,?_⟩
  rw [actualHistoricalOrderedLeftJetJan02,
    actualIntrinsicFixedGroupedRegularAtBaseJan02 S v test flags identity odd
      v0 qs emission short support U e I B hi hY h hLeaf]

end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualIntrinsicFixedRegularTupleAtBaseJan02
#print axioms Step17Source.Occupied.Marked.actualIntrinsicFixedRegularReturnAtBaseJan02
#print axioms Step17Source.Occupied.Marked.actualIntrinsicFixedGroupedRegularAtBaseJan02
#print axioms Step17Source.Occupied.Marked.actualIntrinsicGroupedRegularJetCapValueJan02
