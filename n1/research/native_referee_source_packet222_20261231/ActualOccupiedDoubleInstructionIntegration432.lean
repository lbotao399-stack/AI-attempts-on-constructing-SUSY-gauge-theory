import ActualOccupiedInstructionReceiptNormalized432

/-! Original Repair §1 draws one actual correlated instruction
field independently on each reference lattice. Both have true
grouped component law from physical allocation, not independent
site colors. Product scopes fine and coarse reference fields
separately and retains all shared records in each. Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualRepairInstructionOrbit851 XuGap.ActualRepairColorWord851
open scoped BigOperators

variable {C:Type}[Fintype C][DecidableEq C]
variable {nf nc:ℕ}[NeZero nf][NeZero nc]
local instance : NeZero (384*nf):=⟨by have h:=NeZero.ne nf;omega⟩
local instance : NeZero (384*nc):=⟨by have h:=NeZero.ne nc;omega⟩
variable (Rf Rc:ℕ){Gf Gc:Type}
 [Fintype Gf][Nonempty Gf][DecidableEq Gf][Fintype Gc][Nonempty Gc][DecidableEq Gc]
variable (hnf:2*Rf<nf)(hnc:2*Rc<nc)
variable (af:∀v:ActualInstructionCycleKey (n:=nf) Rf,ActualCycleAllocation
    (cyclePeriod (n:=nf) v.1.val.val-1) C)
variable (ac:∀v:ActualInstructionCycleKey (n:=nc) Rc,ActualCycleAllocation
    (cyclePeriod (n:=nc) v.1.val.val-1) C)
variable (mf:Site (384*nf)→Option C)(mc:Site (384*nc)→Option C)

abbrev ActualDoubleLocalInstruction (c:C):=
  ActualNormalizedLocalInstruction Rf hnf af mf (G:=Gf) c×
  ActualNormalizedLocalInstruction Rc hnc ac mc (G:=Gc) c

def actualDoubleLocalInstructionWeight (c:C)
    (a:ActualDoubleLocalInstruction Rf Rc hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c):ℂ:=
  actualNormalizedLocalInstructionWeight Rf hnf af mf (G:=Gf) c a.1*
  actualNormalizedLocalInstructionWeight Rc hnc ac mc (G:=Gc) c a.2

theorem actualDoubleLocalInstructionNormMass (c:C):
    ∑a:ActualDoubleLocalInstruction Rf Rc hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c,
      ‖actualDoubleLocalInstructionWeight Rf Rc hnf hnc af ac mf mc c a‖=1:=by
  unfold actualDoubleLocalInstructionWeight
  simp only [Fintype.sum_prod_type,norm_mul,←Finset.mul_sum,←Finset.sum_mul]
  rw [actualNormalizedLocalInstructionNormMass,actualNormalizedLocalInstructionNormMass,mul_one]

/-- Exact physical joint factorization of TWO independently drawn
complete correlated fields into actual component restrictions.
Each factor test may use both lattice instructions jointly and
arbitrarily interleaved cycle leaves within its component. -/
theorem actualDoubleInstructionGroupedExpectation
    (f:∀c:C,ActualDoubleLocalInstruction Rf Rc hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c→ℂ):
    let rf:=actualAllocatedInstructionFieldReceipts Rf hnf af mf (G:=Gf)
    let rc:=actualAllocatedInstructionFieldReceipts Rc hnc ac mc (G:=Gc)
    (∑a:DisplacementFields (n:=nf) Rf×ScaledMarks nf Gf,
       ∑b:DisplacementFields (n:=nc) Rc×ScaledMarks nc Gc,
       (instructionLaw Rf a:ℂ)*(instructionLaw Rc b:ℂ)*
         ∏c:C,f c (fun p=>(rf p).read (actualInstructionPieceEquiv Rf a p) c,
                     fun p=>(rc p).read (actualInstructionPieceEquiv Rc b p) c))=
      ∏c:C,∑v:ActualDoubleLocalInstruction Rf Rc hnf hnc af ac mf mc (Gf:=Gf)(Gc:=Gc) c,
        actualDoubleLocalInstructionWeight Rf Rc hnf hnc af ac mf mc c v*f c v:=by
  classical
  intro rf rc
  rw [Finset.sum_comm]
  simp_rw [mul_comm (instructionLaw Rf _:ℂ) (instructionLaw Rc _:ℂ),mul_assoc,←Finset.mul_sum]
  conv_lhs =>
    congr
    ext b
    congr
    · rfl
    rw [actualInstructionFieldFromReceipts Rf rf
      (fun c y=>f c (y,fun p=>(rc p).read (actualInstructionPieceEquiv Rc b p) c))]
  rw [actualInstructionFieldFromReceipts Rc rc]
  apply Finset.prod_congr rfl
  intro c _
  unfold actualDoubleLocalInstructionWeight
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp_rw [←Finset.mul_sum,mul_comm (actualNormalizedLocalInstructionWeight Rf hnf af mf c _)
    (actualNormalizedLocalInstructionWeight Rc hnc ac mc c _),mul_assoc]
  rfl

end Step17Source.Occupied.HardTwo
