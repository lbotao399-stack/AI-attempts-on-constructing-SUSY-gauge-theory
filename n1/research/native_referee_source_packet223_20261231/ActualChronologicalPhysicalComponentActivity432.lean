import ActualChronologicalReferenceInstructionVector432
import ActualChronologicalScalarExtraction432

/-! Actual physical graph component -> actual integrated exterior
activity. Its support, recorded flags and exact marked occurrence
list come from the literal existing occupied component roster;
coefficient is direct same-Gaussian + occupied Haar + two original
instruction-field local fiber integration, not a supplied scalar
activity. True chart-dependent numerical inputs feed the already
concrete ActualChronologicalSelectedVector. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairInstructionOrbit851
open MeasureTheory
open scoped BigOperators

variable {E Seed K Optional ExtLabel:Type*}[Fintype E][DecidableEq E]
 [DecidableEq Seed][DecidableEq K][DecidableEq Optional][LinearOrder ExtLabel][Fintype ExtLabel]
variable (mult:E→ℕ)(N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "S" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey S
variable (D:Key→ActualOutputDecoratedRead N M)
local notation "Comp" => ActualPhysicalComponent N M L cutN S D
variable (read:Key→Finset (ActualOccupiedReferenceKey N M))
variable (TagValue:ActualReferenceTag M→Type*)[∀t,MeasurableSpace (TagValue t)]
variable (tagLaw:∀t,Measure (TagValue t))[∀t,IsProbabilityMeasure (tagLaw t)]
variable {nf nc:ℕ}[NeZero nf][NeZero nc]
local instance : NeZero (384*nf):=⟨by have h:=NeZero.ne nf;omega⟩
local instance : NeZero (384*nc):=⟨by have h:=NeZero.ne nc;omega⟩
variable (Rf Rc:ℕ){Gf Gc:Type}
 [Fintype Gf][Nonempty Gf][DecidableEq Gf][Fintype Gc][Nonempty Gc][DecidableEq Gc]
variable (hnf:2*Rf<nf)(hnc:2*Rc<nc)
variable (af:∀v:ActualInstructionCycleKey (n:=nf) Rf,ActualCycleAllocation
    (cyclePeriod (n:=nf) v.1.val.val-1) Comp)
variable (ac:∀v:ActualInstructionCycleKey (n:=nc) Rc,ActualCycleAllocation
    (cyclePeriod (n:=nc) v.1.val.val-1) Comp)
variable (mf:Site (384*nf)→Option Comp)(mc:Site (384*nc)→Option Comp)
variable (c:Comp)(Bad:Finset (NativeSite M.val))(labels:Key→Finset ExtLabel)

abbrev ComponentRef:=ActualLocalOccupiedReference N M L cutN S D read TagValue c
abbrev ComponentInstruction:=
  ActualDoubleLocalInstruction Rf Rc hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c

/-- This source record's value is the genuine coefficientwise
integration of actual chronological vector at its own reference/
instruction arguments. Geometry, occurrence order and mark groups
are the true selected component; no freely supplied support or
normalization. -/
def actualPhysicalComponentFullActivity {ι:Type*}[Fintype ι][DecidableEq ι]
    (β:ℂ)
    (Q:ComponentRef N M L cutN mult Bset Kset O D read TagValue c→
      ComponentInstruction N M L cutN mult Bset Kset O D Rf Rc hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c→Matrix ι ι ℝ)
    (V:ComponentRef N M L cutN mult Bset Kset O D read TagValue c→
      ComponentInstruction N M L cutN mult Bset Kset O D Rf Rc hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c→
      (ι→ℝ)→GraphExt (Slot M))
    (hLegal:∀i j:ActualOldComponentPosition N M L cutN mult Bset Kset O D c,i≠j→
      Disjoint (labels (actualOldComponentKey N M L cutN mult Bset Kset O D c i))
               (labels (actualOldComponentKey N M L cutN mult Bset Kset O D c j))):
    ActualIntegratedFullActivity (Site:=NativeSite M.val)(ExtLabel:=ExtLabel)(Out:=EndLabel (Slot M)) where
  X:=actualSelectedGasComponentSupport N M L cutN S D c.1
  D:=actualSelectedGasComponentFlags N M L cutN S D Bad c.1
  markedInput:=actualOldMarkedInput N M L cutN mult Bset Kset O D c labels
  markedNonempty:=actualOldMarkedInput_nonempty N M L cutN mult Bset Kset O D c labels
  markedDisjoint:=actualOldMarkedInput_pairwise N M L cutN mult Bset Kset O D c labels hLegal
  value:=actualLocalReferenceInstructionGaussianVector N M L cutN S D read TagValue tagLaw Rf Rc hnf hnc af ac mf mc c β Q V

end Step17Source.Occupied.Marked
