import OriginalActualRectangularThreeListContraction948
import OriginalActualWickOrderedRecords851
import XuGap.ActualStationaryCompleteRepairSigned944

/-! Original Integrand (1) for ONE complete ordered incoming
three-list occurrence (with the actual graph multiplier, coefficient
and fixed held parameters). Exact finite signed Wick expansion
inside the literal full complete raw+repair read. The input data
must be the actual rectangular chart, not independently supplied
contraction matrix or an already-normalized coefficient. This
client is source-only: the all-order original occurrence roster,
actual graph/slot producer, complex norm and absolute convergence
remain separate. -/
noncomputable section
namespace XuGap.ActualCompleteOccupiedWickRepairRead
open MeasureTheory
open scoped BigOperators Matrix
open CliffordAlgebra
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2)
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteRepairRead944
open XuGap.ActualStationaryCompleteRepairSigned944
open XuGap.ActualRepairInstructionJoint948
open XuGap.ActualWickOrderedRecords851
open OriginalActualRectangularThreeListContraction948
open OriginalOffcapInheritedThreeListPair948

variable {f s W : Type*} [Fintype f] [DecidableEq f] [DecidableEq s]
  [AddCommGroup W] [Module ℂ W]
local notation "Ext" => CliffordAlgebra (0:QuadraticForm ℂ W)

/-- A single held occupied rectangular observation, at the actual
raw and repair sample. M, X, Y are the same oblique transfer and
creation-column/removal-row arguments. The supplied graphExp is
the actual exterior polynomial exp(D_z) or its prescribed bounded
extension on separated terms. The input coefficient carries the
actual absent-branch zero. outRead is the actual linear coefficient read after E_H.
Their source equality to the chosen physical chart is not
asserted merely by this datatype. -/
structure OccupiedObservation where
  M : Matrix f f ℂ
  Xcols : Matrix f s ℂ
  Yrows : Matrix s f ℂ
  opn : s→W
  graphExp : Ext
  outRead : Ext→ₗ[ℂ]ℂ
  Iout Iin logLambda : ℂ
  inputScalar gaugeAction : ℂ
  inputCoefficient : ℂ

def OccupiedObservation.pair (D:OccupiedObservation (f:=f)(s:=s)(W:=W))
    (side:s→ActualList):s→s→ℂ:=
  continuedPair side (orderedContract D.M D.Xcols D.Yrows)

def OccupiedObservation.price (D:OccupiedObservation (f:=f)(s:=s)(W:=W)):ℂ:=
  D.inputCoefficient * Complex.exp
    (D.Iout-D.Iin+D.logLambda+D.inputScalar-D.gaugeAction)

def OccupiedObservation.wordCoeff (D:OccupiedObservation (f:=f)(s:=s)(W:=W))
    (side:s→ActualList)(w:List s):ℂ:=
  D.price*D.outRead (D.graphExp*
    actualOpenTransfer D.opn
      (actualWickState (signedBasis s) (signedContraction s (D.pair side)) w))

def OccupiedObservation.recordCoeff (D:OccupiedObservation (f:=f)(s:=s)(W:=W))
    (side:s→ActualList)(r:WickRecord s):ℂ:=
  D.price*D.outRead (D.graphExp*evaluateRecord D.opn (D.pair side) r)

/-- Retain the actual exterior polynomial BEFORE E_H, so the
component products and intersection logarithm are not formed from
individually evaluated scalar reads. The common output reference
and its E_H read are applied only once after multiplication
(Integrand section 3). -/
def OccupiedObservation.wordExterior (D:OccupiedObservation (f:=f)(s:=s)(W:=W))
    (side:s→ActualList)(w:List s):Ext:=
  D.price • (D.graphExp *
    actualOpenTransfer D.opn
      (actualWickState (signedBasis s) (signedContraction s (D.pair side)) w))

def OccupiedObservation.recordExterior (D:OccupiedObservation (f:=f)(s:=s)(W:=W))
    (side:s→ActualList)(r:WickRecord s):Ext:=
  D.price • (D.graphExp*evaluateRecord D.opn (D.pair side) r)

theorem OccupiedObservation.wordExterior_sum
    (D:OccupiedObservation (f:=f)(s:=s)(W:=W))(side:s→ActualList)(w:List s):
    D.wordExterior side w=∑ j:Fin (actualWickRecords w).length,
      D.recordExterior side ((actualWickRecords w).get j):=by
  unfold OccupiedObservation.wordExterior
  rw [actualOccupiedOrderedWickOpen]
  have hsum:∀ ts:List (WickRecord s),
      D.price • (D.graphExp*recordsValue D.opn (D.pair side) ts)=
      (ts.map (D.recordExterior side)).sum:=by
    intro ts
    induction ts with
    | nil=>simp [recordsValue]
    | cons r ts ih=>
      simp only [recordsValue,List.map_cons,List.sum_cons,mul_add,smul_add]
      rw [ih]
      rfl
  rw [hsum]
  conv_lhs => rw [←List.ofFn_get (actualWickRecords w)]
  simp [List.map_ofFn,List.sum_ofFn]

theorem OccupiedObservation.wordCoeff_exterior
    (D:OccupiedObservation (f:=f)(s:=s)(W:=W))(side:s→ActualList)(w:List s):
    D.wordCoeff side w=D.outRead (D.wordExterior side w):=by
  simp [OccupiedObservation.wordCoeff,OccupiedObservation.wordExterior,smul_eq_mul]

theorem OccupiedObservation.recordCoeff_exterior
    (D:OccupiedObservation (f:=f)(s:=s)(W:=W))(side:s→ActualList)(r:WickRecord s):
    D.recordCoeff side r=D.outRead (D.recordExterior side r):=by
  simp [OccupiedObservation.recordCoeff,OccupiedObservation.recordExterior,smul_eq_mul]

/-- The actual contraction and open transfer give precisely the
same finite signed ordered record expansion, with each record
carrying the COMMON graph, price and linear read. No independent
averaging of the reference wedge or selection of new scalar. -/
theorem OccupiedObservation.wordCoeff_sum
    (D:OccupiedObservation (f:=f)(s:=s)(W:=W))(side:s→ActualList)(w:List s):
    D.wordCoeff side w=∑ j:Fin (actualWickRecords w).length,
      D.recordCoeff side ((actualWickRecords w).get j):=by
  unfold OccupiedObservation.wordCoeff
  rw [actualOccupiedOrderedWickOpen]
  have hsum:∀ ts:List (WickRecord s),
      D.price*D.outRead (D.graphExp*recordsValue D.opn (D.pair side) ts)=
      (ts.map (D.recordCoeff side)).sum:=by
    intro ts
    induction ts with
    | nil=>simp [recordsValue]
    | cons r ts ih=>
      simp only [recordsValue,List.map_cons,List.sum_cons,mul_add,map_add]
      change D.price*D.outRead (D.graphExp*evaluateRecord D.opn (D.pair side) r)+
        D.price*D.outRead (D.graphExp*recordsValue D.opn (D.pair side) ts)=_
      rw [ih]
      rfl
  rw [hsum]
  conv_lhs => rw [←List.ofFn_get (actualWickRecords w)]
  simp [List.map_ofFn,List.sum_ofFn]

variable {n m:ℕ} {A B T:Type}[Fintype A][Fintype B][Fintype T]
variable {K:Type*}[Fintype K] {State O:Type*} {y:ℝ}
variable {C Aux G X:Type*}[Fintype C][DecidableEq C][Fintype Aux]
  [DecidableEq Aux][Fintype G][Fintype X]

/-- Actual coefficient source of a fixed chosen ordered occurrence,
with every original raw tag/tree/repair sample still visible.
Only the exact finite Wick sum is passed through the literal
complete signed read. The actual prepared integrability must be
given for the full record coefficients. No interacting conditional
independence, no uncut exponential convergence, no derivative
support estimate is inferred. -/
theorem actual_complete_occupied_wick_read
    (D:CompleteRawStep (n:=n)(m:=m)(A:=A)(B:=B)(T:=T)(K:=K) State O y)
    (len:C→ℕ)(x:State)(side:s→ActualList)(w:List s)
    (obs:O→Colours len→(Aux→G)→(X→SU2)→(X→ℝ)→
      OccupiedObservation (f:=f)(s:=s)(W:=W))
    (hAux:∀ (j:Fin (actualWickRecords w).length) o,
      AuxIntegrable len (fun c a g t=>
        (obs o c a g t).recordCoeff side ((actualWickRecords w).get j)))
    (hRaw:∀ (j:Fin (actualWickRecords w).length),
      D.Adm (fun o=>repairAuxRead len (fun c a g t=>
        (obs o c a g t).recordCoeff side ((actualWickRecords w).get j)))) :
    completeRepairRead D len (fun o c a g t=>(obs o c a g t).wordCoeff side w) x =
      ∑ j:Fin (actualWickRecords w).length,
        completeRepairRead D len (fun o c a g t=>
          (obs o c a g t).recordCoeff side ((actualWickRecords w).get j)) x:=by
  have h: (fun o c a g t=>(obs o c a g t).wordCoeff side w)=
      (fun o c a g t=>∑ j:Fin (actualWickRecords w).length,
        (obs o c a g t).recordCoeff side ((actualWickRecords w).get j)):=by
    funext o c a g t
    exact (obs o c a g t).wordCoeff_sum side w
  rw [h]
  exact complete_repair_signed_finite_sum D len
    (fun j o c a g t=>(obs o c a g t).recordCoeff side ((actualWickRecords w).get j))
    hAux hRaw x

end XuGap.ActualCompleteOccupiedWickRepairRead
end
#print axioms XuGap.ActualCompleteOccupiedWickRepairRead.actual_complete_occupied_wick_read
