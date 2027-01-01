import ActualFinitePhysicalPathReadAgreement432
import ActualGeneratedPayloadAssignedReadEq432

/-! Selected actual old O/C finite path read relation and direct
one-assignment generated payload equality. The open target and
pair partner indices are fixed actual labels. Changed-chart
coefficients are read on the original selected path subtype
using the exact source relation. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListPhysicalPaths851
open OriginalActualThreeListOpenPairPaths851 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
open XuGap.ActualWickGeneratedBase851
noncomputable section
namespace ActualFinitePathReadAgreement432
variable {f c Read:Type}[Fintype f][DecidableEq f][Fintype c]{agree:Read→Prop}
variable {Pplus Pplus' J J' Pc Pc' Pminus Pminus' P P' M M' Mc Mc':PathMatrix f f}
variable {Ep Ep':PathMatrix c f}{Eh Eh':PathMatrix f c}
variable {ap:ActualPathReadRegistry432 Pplus Read}{ap':ActualPathReadRegistry432 Pplus' Read}
variable {j:ActualPathReadRegistry432 J Read}{j':ActualPathReadRegistry432 J' Read}
variable {pc:ActualPathReadRegistry432 Pc Read}{pc':ActualPathReadRegistry432 Pc' Read}
variable {am:ActualPathReadRegistry432 Pminus Read}{am':ActualPathReadRegistry432 Pminus' Read}
variable {p:ActualPathReadRegistry432 P Read}{p':ActualPathReadRegistry432 P' Read}
variable {m:ActualPathReadRegistry432 M Read}{m':ActualPathReadRegistry432 M' Read}
variable {mc:ActualPathReadRegistry432 Mc Read}{mc':ActualPathReadRegistry432 Mc' Read}
variable {ep:ActualPathReadRegistry432 Ep Read}{ep':ActualPathReadRegistry432 Ep' Read}
variable {eh:ActualPathReadRegistry432 Eh Read}{eh':ActualPathReadRegistry432 Eh' Read}

def creation(hp:ActualFinitePathReadAgreement432 ap ap' agree)
    (hj:ActualFinitePathReadAgreement432 j j' agree)
    (hc:ActualFinitePathReadAgreement432 pc pc' agree):
    ActualFinitePathReadAgreement432
      (ActualPathReadRegistry432.actualCreationReads432 ap j pc)
      (ActualPathReadRegistry432.actualCreationReads432 ap' j' pc') agree:=
  ((hp.mul hj).transpose).col
    ((hc.col (refl ActualPathReadRegistry432.zero)).col
      ((refl ActualPathReadRegistry432.one).col (refl ActualPathReadRegistry432.zero)))

def removal(hm:ActualFinitePathReadAgreement432 am am' agree)
    (hp:ActualFinitePathReadAgreement432 p p' agree):
    ActualFinitePathReadAgreement432
      (ActualPathReadRegistry432.actualRemovalReads432 am p)
      (ActualPathReadRegistry432.actualRemovalReads432 am' p') agree:=
  hm.row (((refl ActualPathReadRegistry432.zero).row hp.adj).row
    ((refl ActualPathReadRegistry432.zero).row (refl ActualPathReadRegistry432.one)))

def physicalOpen
    (hp:ActualFinitePathReadAgreement432 ap ap' agree)
    (hj:ActualFinitePathReadAgreement432 j j' agree)
    (hc:ActualFinitePathReadAgreement432 pc pc' agree)
    (hm:ActualFinitePathReadAgreement432 am am' agree)
    (hP:ActualFinitePathReadAgreement432 p p' agree)
    (he:ActualFinitePathReadAgreement432 ep ep' agree)
    (hh:ActualFinitePathReadAgreement432 eh eh' agree):
    ActualFinitePathReadAgreement432
      (ActualPathReadRegistry432.actualOpenReads432 ap j pc am p ep eh)
      (ActualPathReadRegistry432.actualOpenReads432 ap' j' pc' am' p' ep' eh') agree:=
  (he.mul (creation hp hj hc)).transpose.col ((removal hm hP).mul hh)

def physicalPair
    (hp:ActualFinitePathReadAgreement432 ap ap' agree)
    (hj:ActualFinitePathReadAgreement432 j j' agree)
    (hc:ActualFinitePathReadAgreement432 pc pc' agree)
    (hm:ActualFinitePathReadAgreement432 am am' agree)
    (hP:ActualFinitePathReadAgreement432 p p' agree)
    (hM:ActualFinitePathReadAgreement432 m m' agree)
    (hMc:ActualFinitePathReadAgreement432 mc mc' agree):
    ActualFinitePathReadAgreement432
      (ActualPathReadRegistry432.actualPairReads432 ap j pc am p m mc)
      (ActualPathReadRegistry432.actualPairReads432 ap' j' pc' am' p' m' mc') agree:=
  let Y:=removal hm hP
  let X:=creation hp hj hc
  (((Y.mul hM).mul X).transpose.add ((Y.mul hMc).mul X)).continued actualSide

end ActualFinitePathReadAgreement432

variable {K Out Read:Type}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)
variable {O O':PathMatrix K Out}{C C':PathMatrix K K}
variable {o:ActualPathReadRegistry432 O Read}{o':ActualPathReadRegistry432 O' Read}
variable {c:ActualPathReadRegistry432 C Read}{c':ActualPathReadRegistry432 C' Read}
variable {agree:Read→Prop}
local instance (i:Fin n):Fintype (OpenOccurrence key O i):=by
  letI:∀out:Out,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  infer_instance
local instance (i:Fin n)(j:K):Fintype (C.Path (key i) j):=C.finite (key i) j

/-- Actual pulled-back new-chart numerical coefficient on the
literal original selected finite path labels. This is the same
assignment type: open target and sent partner do not move. -/
def actualPhysicalOpenPullCoeff432
    (h:ActualFinitePathReadAgreement432 o o' agree):
    ∀i:Fin n,OpenOccurrence key O i→ℂ:=
  fun i p=>O'.coef (key i) p.1 (h.shape (key i) p.1 p.2)

def actualPhysicalPairPullCoeff432
    (h:ActualFinitePathReadAgreement432 c c' agree):
    ∀i j:Fin n,C.Path (key i) (key j)→ℂ:=
  fun i j p=>C'.coef (key i) (key j) (h.shape (key i) (key j) p)

/-- Complete original chosen assignment reads suffice, even
if *all unchosen* numerical path coefficients change. The
coefficient on the new chart is pulled back by the actual
selected O/C label relation. The common structural target/match
mask, signs and h remain literal. -/
theorem actualPhysicalAssignmentPayloadReadEq432
    (ho:ActualFinitePathReadAgreement432 o o' agree)
    (hc:ActualFinitePathReadAgreement432 c c' agree)
    (slotRead:K→List Read)(outRead:Out→List Read)
    (d:ActualPhysicalAssignment key O C)(h:ℝ)(out:Finset Out)
    (hr:∀e∈actualPhysicalAssignmentReads432 key O C o c slotRead outRead d,agree e):
    generatedActualPayload (fun i p=>O.coef (key i) p.1 p.2)
      (fun i j p=>C.coef (key i) (key j) p) (fun _ p=>p.1) h out d=
    generatedActualPayload (actualPhysicalOpenPullCoeff432 key ho)
      (actualPhysicalPairPullCoeff432 key hc) (fun _ p=>p.1) h out d:=by
  apply actualGeneratedPayloadAssignedReadEq432
  intro i
  have hi:∀e∈actualAssignedSlotReadList432 key O C o c slotRead outRead i (d i),agree e:=by
    intro e he
    apply hr
    exact List.mem_flatMap.mpr ⟨i,by simp,he⟩
  rcases hd:d i with p|⟨p|p⟩
  · exact ho.coeff (key i) p.1 p.2 (fun e he=>hi e (by
      simp [actualAssignedSlotReadList432,hd,he]))
  · exact hc.coeff (key i) (key p.1) p.2 (fun e he=>hi e (by
      simp [actualAssignedSlotReadList432,hd,he]))
  · trivial

end
end Step17Source.Occupied.Marked
