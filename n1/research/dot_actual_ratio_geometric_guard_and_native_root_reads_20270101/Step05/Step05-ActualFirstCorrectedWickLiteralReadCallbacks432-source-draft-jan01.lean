import Step05ActualFirstCompleteThreeGridReadAgreement432
import B7ActualFirstVariableCorrectedHeldWick432

/-! Bind the ACTUAL first variable corrected primitive constructors'
four numerical link read callbacks to distinct literal physical
three-grid tokens. This preserves countable ordered path shapes and
each recorded repeated transport read. Complete original selected
guard/region/owner support is added by the separate Ψ producer. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.Marked.CorrectedVariableFirst
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
open scoped BigOperators
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualFirstReadW432(cutN:Paper.Lattice N)(e:Paper.Lattice N×Fin 4):
    List(ActualFirstPhysicalRead432 N M):=
  [.compatible ((siteEquiv N cutN).symm e.1,e.2)]
def actualFirstReadX432(cutN:Paper.Lattice N)(e:Paper.Lattice N×Fin 4):
    List(ActualFirstPhysicalRead432 N M):=
  [.column ((siteEquiv N cutN).symm e.1,e.2)]
def actualFirstReadVs432(cutN:Paper.Lattice N)(e:Paper.Lattice N×Fin 4):
    List(ActualFirstPhysicalRead432 N M):=
  [.incoming ((siteEquiv N cutN).symm e.1,e.2)]
def actualFirstReadUs432(cutC:Paper.Lattice M)(e:Paper.Lattice M×Fin 4):
    List(ActualFirstPhysicalRead432 N M):=
  [.coarse ((siteEquiv M cutC).symm e.1,e.2)]

theorem actualFirstReadWToken432(cutN:Paper.Lattice N)(e:Link N.val):
    actualFirstReadW432 N M cutN (siteEquiv N cutN e.1,e.2)=[.compatible e]:=by
  simp [actualFirstReadW432]
theorem actualFirstReadXToken432(cutN:Paper.Lattice N)(e:Link N.val):
    actualFirstReadX432 N M cutN (siteEquiv N cutN e.1,e.2)=[.column e]:=by
  simp [actualFirstReadX432]
theorem actualFirstReadVsToken432(cutN:Paper.Lattice N)(e:Link N.val):
    actualFirstReadVs432 N M cutN (siteEquiv N cutN e.1,e.2)=[.incoming e]:=by
  simp [actualFirstReadVs432]
theorem actualFirstReadUsToken432(cutC:Paper.Lattice M)(e:Link M.val):
    actualFirstReadUs432 N M cutC (siteEquiv M cutC e.1,e.2)=[.coarse e]:=by
  simp [actualFirstReadUs432]

variable {I R FineCell CoarseCell:Type}[Fintype I][DecidableEq I][Fintype R]
variable (A:ActualFirstHeldPhysicalCoordinates N I R)

/-- The true variable-m first W/X/Vstar/Us primitive bank, now
with no independent numerical read callback parameter. No change
to any path coefficient, weight, primitive or same held law. -/
def actualFirstVariableCorrectedLiteralReadWick432
    (L m:ℕ)(hL:0<L)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (U:Config M.val)(gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site (N*2).val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (η K a:ℝ)(wave:ℂ)(z:A.used→ℝ):
    ActualPhysicalWickPrimitiveBank N M (ActualFirstPhysicalRead432 N M):=
  firstWickVariableCorrected A L m hL cutF cutC U gf gc CF CC fitF fitC
    aF aC d0 χ forest η K a
    (actualFirstReadW432 N M cutF) (actualFirstReadX432 N M cutF)
    (actualFirstReadVs432 N M cutF) (actualFirstReadUs432 N M cutC) wave z

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstReadWToken432
