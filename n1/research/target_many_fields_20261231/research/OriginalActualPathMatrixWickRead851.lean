import OriginalActualThreeListOpenPairPaths851
import OriginalActualWickPhysicalKey851
import Mathlib.Tactic

/-! Binds the complete positive physical path matrices directly to the
actual ordered Wick coefficient read. Every open occurrence includes
its literal output target and path; every pair roster includes every
full physical target key. The supplied path matrix weight is ≥1 (true
of exp of nonnegative physical length). No new hrow or numeric matrix
absolute substitution. -/
namespace XuGap.ActualPathMatrixWickRead851
open OriginalActualCompletePathMatrix948 ActualWickPhysicalKey851 ActualWickGeneratedBase851
open scoped BigOperators
noncomputable section
variable {K Out:Type}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)(O:PathMatrix K Out)(C:PathMatrix K K)

abbrev OpenOccurrence (i:Fin n):Type:=Σ out:Out,O.Path (key i) out
local instance (i:Fin n):Fintype (OpenOccurrence key O i):=by
  letI : ∀ out:Out,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  infer_instance
local instance (i:Fin n)(j:K):Fintype (C.Path (key i) j):=C.finite (key i) j

def openCoefficient (i:Fin n)(p:OpenOccurrence key O i):ℂ:=O.coef (key i) p.1 p.2

def openWeight (i:Fin n)(p:OpenOccurrence key O i):ℝ:=‖openCoefficient key O i p‖*O.weight (key i) p.1 p.2

def pairCoefficient (i:Fin n)(j:K)(p:C.Path (key i) j):ℂ:=C.coef (key i) j p

def pairWeight (i:Fin n)(j:K)(p:C.Path (key i) j):ℝ:=‖pairCoefficient key C i j p‖*C.weight (key i) j p

omit [Fintype K] [LinearOrder Out] in
theorem openWeightSum (i:Fin n): (∑p:OpenOccurrence key O i,openWeight key O i p)=∑ j,absPrice O (key i) j:=by
  letI : ∀ out:Out,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  change (∑p:Σ out:Out,O.Path (key i) out,‖O.coef (key i) p.1 p.2‖*O.weight (key i) p.1 p.2)=_
  rw [Fintype.sum_sigma]
  rfl

theorem pairWeightSum (i:Fin n): (∑ j:K,∑p:C.Path (key i) j,pairWeight key C i j p)=∑ j,absPrice C (key i) j:=rfl

def actualPathWickRead (h:ℝ)(out:Finset Out):ℂ:=
  originalActualBaseRead (openCoefficient key O) (fun i j=>pairCoefficient key C i (key j))
    (fun _ p=>p.1) h out

theorem actualPathWickRowBound (h s b:ℝ)(out:Finset Out)(hh:0<h)(hb:0<b)
    (hO:PathRow O s)(hC:PathRow C b)
    (hOw:∀i j p,1≤O.weight i j p)(hCw:∀i j p,1≤C.weight i j p):
    ‖actualPathWickRead key O C h out‖≤(s+2*(Real.sqrt b/h))^n:=by
  unfold actualPathWickRead
  exact actualFullPhysicalKeyBaseBound key (openCoefficient key O) (pairCoefficient key C) (fun _ p=>p.1)
    (openWeight key O) (pairWeight key C) h b s out hh hb
    (fun i p=>le_mul_of_one_le_right (norm_nonneg _) (hOw (key i) p.1 p.2))
    (fun i j p=>le_mul_of_one_le_right (norm_nonneg _) (hCw (key i) j p))
    (fun i=>by rw [openWeightSum]; exact hO (key i))
    (fun i=>by rw [pairWeightSum]; exact hC (key i))

end
end XuGap.ActualPathMatrixWickRead851
#print axioms XuGap.ActualPathMatrixWickRead851.openWeightSum
#print axioms XuGap.ActualPathMatrixWickRead851.pairWeightSum
#print axioms XuGap.ActualPathMatrixWickRead851.actualPathWickRowBound
