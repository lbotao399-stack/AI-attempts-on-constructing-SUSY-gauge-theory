import ActualFirstDirectHeldCompleteSource432

/-! Before selecting a Used marginal, the same actual corrected
primitive path types, lifts, ordered read tokens and weights are
available independently of the numerical W/X/Vs/Us fields. This is
the precise shape-only reentry; it does not identify their coefficients
or allow use of reference numerical values. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
variable {N M:ℕ+}{Read:Type}
abbrev FirstPhysicalPrimitiveFields432 (N M:ℕ+):Type:=
  Paper.GaugeField N × Paper.GaugeField N × Paper.GaugeField N × Paper.GaugeField M

variable (L m:ℕ)(hL:0<L)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rW rX rVs:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)

def firstPreGraphWickFields432 (z:ℂ)(F:FirstPhysicalPrimitiveFields432 N M):
    ActualPhysicalWickPrimitiveBank N M Read:=
  actualFirstVariableCorrectedSharpWickDistinctP1 L m hL
    F.1 F.2.1 F.2.2.1 F.2.2.2 cutF cutC η K a rW rX rVs rC z

def firstPreGraphMeasuredFields432
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
    (z:ℂ)(F:FirstPhysicalPrimitiveFields432 N M):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualFirstVariableCorrectedGraph L m hL F.1 F.2.1 F.2.2.2
    cutF cutC η K a rW rX rC Gout z

def firstPreGraphContourFields432 (z:ℂ)(F:FirstPhysicalPrimitiveFields432 N M):
    ActualRootContourPathFamily (SpinCompression N M) Read:=
  actualFirstVariableCorrectedContour L m hL F.1 F.2.1 F.2.2.2
    cutF cutC η K a rW rX rC z

local notation "F0" => ((fun _=>1),(fun _=>1),(fun _=>1),(fun _=>1))
local notation "Wick" z => firstPreGraphWickFields432 L m hL cutF cutC η K a rW rX rVs rC z

-- These are exact structural induction targets of the recovered
-- literal Path algebra: all variations occur in coefficient fields.
-- None has been elaborated against the missing original dependencies.

def firstPreGraphPplusShape432(z:ℂ):
    ActualHeldPhysicalPathIdentity (fun f=>(Wick z f).Pplus) F0:=
  ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩

def firstPreGraphJShape432(z:ℂ):
    ActualHeldPhysicalPathIdentity (fun f=>(Wick z f).J) F0:=
  ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩

def firstPreGraphPminusShape432(z:ℂ):
    ActualHeldPhysicalPathIdentity (fun f=>(Wick z f).Pminus) F0:=
  ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩

def firstPreGraphPShape432(z:ℂ):
    ActualHeldPhysicalPathIdentity (fun f=>(Wick z f).P) F0:=
  ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩

def firstPreGraphPcShape432(z:ℂ):
    ActualHeldPhysicalPathIdentity (fun f=>(Wick z f).Pc) F0:=
  ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩

def firstPreGraphM0Shape432(z:ℂ):
    ActualHeldPhysicalPathIdentity (fun f=>(Wick z f).M0) F0:=
  ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩

def firstPreGraphMcShape432(z:ℂ):
    ActualHeldPhysicalPathIdentity (fun f=>(Wick z f).Mc) F0:=
  ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩

def firstPreGraphEpShape432(z:ℂ):
    ActualHeldPhysicalPathIdentity (fun f=>(Wick z f).Ep) F0:=
  ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩

def firstPreGraphEhShape432(z:ℂ):
    ActualHeldPhysicalPathIdentity (fun f=>(Wick z f).Eh) F0:=
  ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
def firstPreGraphGraphShape432
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ):
    ActualHeldPhysicalPathIdentity
      (firstPreGraphMeasuredFields432 L m hL cutF cutC η K a rW rX rC Gout z) F0:=
  ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
def firstPreGraphContourShape432(z ζ:ℂ):
    ActualHeldPhysicalPathIdentity
      (fun f=>(firstPreGraphContourFields432 L m hL cutF cutC η K a rW rX rC z f).bank ζ) F0:=
  ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩

end Step17Source.Occupied.Marked.OlderReferenceFirst
