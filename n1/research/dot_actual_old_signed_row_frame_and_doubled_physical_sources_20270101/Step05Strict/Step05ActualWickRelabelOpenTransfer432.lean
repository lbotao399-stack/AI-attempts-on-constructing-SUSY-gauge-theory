import Step05ActualFormalWickRelabel432

/-! Literal original open transfer on the formal Wick algebra. The
Fin n physical key relabel commutes with evaluating actual output
open vectors. All correlations stay the same; not an extra norm or
new Wick law. -/
noncomputable section
namespace XuGap.ActualWickOrderedRecords851
open CliffordAlgebra
variable {S T W:Type*}[AddCommGroup W][Module ℂ W]
variable [DecidableEq S][DecidableEq T]

def actualOpenTransfer (opn:S→W):
    CliffordAlgebra (0:QuadraticForm ℂ (S→₀ℂ))→ₐ[ℂ]CliffordAlgebra (0:QuadraticForm ℂ W):=
  CliffordAlgebra.lift _ ⟨(ι (0:QuadraticForm ℂ W)).comp (Finsupp.linearCombination ℂ opn),fun x=>by
    simp [LinearMap.comp_apply,ι_sq_scalar]⟩

theorem actualOpenTransferMap432 (opn:S→W):
    actualOpenTransfer opn = ExteriorAlgebra.map (Finsupp.linearCombination ℂ opn):=by
  apply CliffordAlgebra.hom_ext
  ext x
  simp [actualOpenTransfer,ExteriorAlgebra.map_apply_ι]

theorem actualOpenTransferRelabel432 (f:S→T)(opn:T→W):
    (actualOpenTransfer opn).comp (ExteriorAlgebra.map (actualWickFormalRelabelLinear432 f))=
      actualOpenTransfer (opn∘f):=by
  rw [actualOpenTransferMap432,actualOpenTransferMap432,ExteriorAlgebra.map_comp_map]
  congr 1
  ext i
  simp [actualWickFormalRelabelLinear432,signedBasis,Finsupp.linearCombination_single]

theorem actualWickOpenRelabel432 (f:S→T)(c:T→T→ℂ)(opn:T→W)(l:List S):
    actualOpenTransfer (opn∘f)
      (actualWickState (signedBasis S) (signedContraction S (fun i j=>c (f i) (f j))) l)=
      actualOpenTransfer opn
        (actualWickState (signedBasis T) (signedContraction T c) (l.map f)):=by
  rw [←actualOpenTransferRelabel432,AlgHom.comp_apply,actualWickFormalRelabel432]

end XuGap.ActualWickOrderedRecords851
#print axioms XuGap.ActualWickOrderedRecords851.actualWickOpenRelabel432
