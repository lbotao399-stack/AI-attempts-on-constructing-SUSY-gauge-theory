import Step05ActualThreeListExteriorInputWick432

/-! Transport the actual ordered formal Wick state along the exact
numbered physical key map. Original base uses Fin n formal slots;
this moves them to literal ActualSlots without changing contractions. -/
noncomputable section
namespace XuGap.ActualWickOrderedRecords851
open CliffordAlgebra
variable {V W:Type*}[AddCommGroup V][Module ℂ V][AddCommGroup W][Module ℂ W]

theorem actualWickContractMap432 (L:V→ₗ[ℂ] W)
    (d:Module.Dual ℂ V)(e:Module.Dual ℂ W)
    (h:∀ v,e (L v)=d v)(x:ExteriorAlgebra ℂ V):
    ExteriorAlgebra.map L (contractLeft (Q:=(0:QuadraticForm ℂ V)) d x)=
      contractLeft (Q:=(0:QuadraticForm ℂ W)) e (ExteriorAlgebra.map L x):=by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap=>simp [contractLeft_algebraMap]
  | add x y hx hy=>simp [map_add,hx,hy]
  | ι_mul v x ih=>
    rw [contractLeft_ι_mul,map_sub,map_smul,map_mul,ExteriorAlgebra.map_apply_ι,
      map_mul,ExteriorAlgebra.map_apply_ι,contractLeft_ι_mul,h,ih]

variable {S T:Type*}[DecidableEq S][DecidableEq T]

def actualWickFormalRelabelLinear432 (f:S→T):(S→₀ℂ)→ₗ[ℂ](T→₀ℂ):=
  Finsupp.linearCombination ℂ (signedBasis T∘f)

theorem actualWickFormalRelabelBasis432 (f:S→T)(i:S):
    actualWickFormalRelabelLinear432 f (signedBasis S i)=signedBasis T (f i):=by
  simp [actualWickFormalRelabelLinear432,signedBasis,Finsupp.linearCombination_single]

theorem actualWickFormalRelabelContraction432 (f:S→T)(c:T→T→ℂ)
    (i:S)(x:S→₀ℂ):
    signedContraction T c (f i) (actualWickFormalRelabelLinear432 f x)=
      signedContraction S (fun a b=>c (f a) (f b)) i x:=by
  induction x using Finsupp.induction_linear with
  | zero=>simp
  | add x y hx hy=>simp [map_add,hx,hy]
  | single j a=>
    simp [actualWickFormalRelabelLinear432,signedContraction,
      Finsupp.linearCombination_single,Function.comp_def,signedBasis]

theorem actualWickFormalRelabel432 (f:S→T)(c:T→T→ℂ)(l:List S):
    ExteriorAlgebra.map (actualWickFormalRelabelLinear432 f)
      (actualWickState (signedBasis S) (signedContraction S (fun i j=>c (f i) (f j))) l)=
      actualWickState (signedBasis T) (signedContraction T c) (l.map f):=by
  induction l with
  | nil=>simp [actualWickState]
  | cons i l ih=>
    simp only [List.map_cons,actualWickState,map_add,map_mul]
    rw [ExteriorAlgebra.map_apply_ι,actualWickFormalRelabelBasis432,ih,
      actualWickContractMap432 _ _ _ (actualWickFormalRelabelContraction432 f c i),ih]

end XuGap.ActualWickOrderedRecords851
#print axioms XuGap.ActualWickOrderedRecords851.actualWickFormalRelabel432
