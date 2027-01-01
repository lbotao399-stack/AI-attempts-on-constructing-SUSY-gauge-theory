import Step05ActualWickAssignedPathDifference432
import ActualChronologicalSelectedPostWickPaths432

/-! Literal actual selected component Graph/Log changed numerical
coefficients on a common structural path bank. The ordered exterior
word is shared exactly; factor central scalars before the difference.
No replacement of graph words, guards or incidence divisors. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948
open XuGap.ActualWickOrderedRecords851 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualWickGeneratedBase851
open scoped BigOperators Matrix
variable {G:Type*}[Fintype G][LinearOrder G][DecidableEq G]
variable (D SLog:PathMatrix G G)

local instance postGraphFinite432:Fintype (ActualPostGraphKey D):=by
  letI:∀p q:G,Fintype (D.Path p q):=D.finite
  infer_instance
local instance closedScalarFinite432:Fintype (ActualClosedScalarKey SLog):=by
  letI:∀p:G,Fintype (SLog.Path p p):=fun p=>SLog.finite p p
  infer_instance
local instance postGraphDecidable432:DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance closedScalarDecidable432:DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable {Old Seed K Optional:Type*}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (mult:ActualStageExponentKey D SLog Old→ℕ)
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank

def actualPostWickScalar432 (h:ℝ)
    (d:∀i j,D.Path i j→ℂ)(s:∀i j,SLog.Path i j→ℂ)(i:Key):ℂ:=
  match i.1 with
  | .inr (.inr (.inr ⟨.inr (.inl r),_⟩))=>(h:ℂ)^2*d r.1 r.2.1 r.2.2
  | .inr (.inr (.inr ⟨.inr (.inr r),_⟩))=>s r.1 r.1 r.2
  | _=>1

def actualPostWickWord432 (i:Key):GraphExt G:=
  match i.1 with
  | .inr (.inr (.inr ⟨.inr (.inl r),_⟩))=>
      openProduct (signedBasis (EndLabel G)) [.inl r.1,.inr r.2.1]
  | _=>1

def actualPostWickPhysicalWeight432 (i:Key):ℝ:=
  match i.1 with
  | .inr (.inr (.inr ⟨.inr (.inl r),_⟩))=>D.weight r.1 r.2.1 r.2.2
  | .inr (.inr (.inr ⟨.inr (.inr r),_⟩))=>SLog.weight r.1 r.1 r.2
  | _=>1

theorem actualPostWickShapeScalarExact432 (h:ℝ)(i:Key):
    actualSelectedPostWickOccurrence D SLog mult Bset Kset O h i=
      actualPostWickScalar432 D SLog mult Bset Kset O h D.coef SLog.coef i •
      actualPostWickWord432 D SLog mult Bset Kset O i:=by
  unfold actualSelectedPostWickOccurrence actualPostWickScalar432 actualPostWickWord432
  split <;> simp [actualPostGraphWeightedOccurrence,actualClosedScalarOccurrence,Algebra.algebraMap_eq_smul_one]

theorem actualPostWickWordL1_le432 (i:Key):
    actualExteriorL1 (actualPostWickWord432 D SLog mult Bset Kset O i)≤1:=by
  unfold actualPostWickWord432
  split
  · exact actualCanonicalAllTargets _
  · rw [actualPostWickL1_one]

theorem actualPostWickPhysicalWeightGE432 (i:Key)
    (wD:XuGap.ActualThreeListCompleteWick851.weightGEOne D)
    (wS:XuGap.ActualThreeListCompleteWick851.weightGEOne SLog):
    1≤actualPostWickPhysicalWeight432 D SLog mult Bset Kset O i:=by
  unfold actualPostWickPhysicalWeight432
  split
  · exact wD _ _ _
  · exact wS _ _ _
  · exact le_rfl

private theorem actualPostWickCentralList432 (l:List (ℂ×GraphExt G)):
    (l.map fun p=>p.1 • p.2).prod=(l.map Prod.fst).prod • (l.map Prod.snd).prod:=by
  induction l with
  | nil=>simp
  | cons p l ih=>
    simp only [List.map_cons,List.prod_cons,ih]
    exact smul_mul_smul_comm _ _ _ _

private theorem actualPostWickWordListL1432 (l:List (GraphExt G))
    (hl:∀x∈l,actualExteriorL1 x≤1):
    actualExteriorL1 l.prod≤1:=by
  induction l with
  | nil=>simp [actualPostWickL1_one]
  | cons a l ih=>
    simp only [List.prod_cons]
    exact (actualExteriorL1_mul_le _ _).trans
      ((mul_le_mul (hl a (by simp)) (ih fun x hx=>hl x (by simp [hx]))
        (actualExteriorL1_nonneg _) (by norm_num: (0:ℝ)≤1)).trans_eq (one_mul _))

variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)
local notation "Pos" => ActualOldComponentPosition N M L cutN mult Bset Kset O read c
local notation "key" => actualOldComponentKey N M L cutN mult Bset Kset O read c

def actualPostWickNumericalProduct432 (h:ℝ)
    (d:∀i j,D.Path i j→ℂ)(s:∀i j,SLog.Path i j→ℂ):GraphExt G:=
  (List.ofFn fun i:Pos=>
    actualPostWickScalar432 D SLog mult Bset Kset O h d s (key i) •
    actualPostWickWord432 D SLog mult Bset Kset O (key i)).prod

theorem actualPostWickNumericalProduct_exact432 (h:ℝ):
    actualPostWickNumericalProduct432 D SLog mult N M L cutN Bset Kset O read c h D.coef SLog.coef=
      actualLocalPostWickProduct D SLog mult N M L cutN Bset Kset O read c h:=by
  unfold actualPostWickNumericalProduct432 actualLocalPostWickProduct
  simp only [actualPostWickShapeScalarExact432]

theorem actualPostWickNumericalProductFactor432 (h:ℝ)
    (d:∀i j,D.Path i j→ℂ)(s:∀i j,SLog.Path i j→ℂ):
    actualPostWickNumericalProduct432 D SLog mult N M L cutN Bset Kset O read c h d s=
      (∏i:Pos,actualPostWickScalar432 D SLog mult Bset Kset O h d s (key i)) •
      (List.ofFn fun i:Pos=>actualPostWickWord432 D SLog mult Bset Kset O (key i)).prod:=by
  let l:=List.ofFn fun i:Pos=>
    (actualPostWickScalar432 D SLog mult Bset Kset O h d s (key i),
     actualPostWickWord432 D SLog mult Bset Kset O (key i))
  have he:=actualPostWickCentralList432 l
  simpa [l,List.map_ofFn,List.prod_ofFn,actualPostWickNumericalProduct432] using he

theorem actualPostWickNumericalProductDifference432 (h t:ℝ)(ht:1≤t)
    (dP dM:∀i j,D.Path i j→ℂ)(sP sM:∀i j,SLog.Path i j→ℂ)
    (wD:XuGap.ActualThreeListCompleteWick851.weightGEOne D)
    (wS:XuGap.ActualThreeListCompleteWick851.weightGEOne SLog):
    let x:=fun i:Pos=>actualPostWickScalar432 D SLog mult Bset Kset O h dP sP (key i)
    let y:=fun i:Pos=>actualPostWickScalar432 D SLog mult Bset Kset O h dM sM (key i)
    let w:=fun i:Pos=>actualPostWickPhysicalWeight432 D SLog mult Bset Kset O (key i)
    t*actualExteriorL1
      (actualPostWickNumericalProduct432 D SLog mult N M L cutN Bset Kset O read c h dP sP-
       actualPostWickNumericalProduct432 D SLog mult N M L cutN Bset Kset O read c h dM sM)≤
      (∏i:Pos,(‖y i‖*w i+t*(‖x i-y i‖*w i)))-(∏i:Pos,‖y i‖*w i):=by
  classical
  intro x y w
  let B:GraphExt G:=(List.ofFn fun i:Pos=>actualPostWickWord432 D SLog mult Bset Kset O (key i)).prod
  have hB:actualExteriorL1 B≤1:=by
    apply actualPostWickWordListL1432
    intro v hv
    obtain ⟨i,hi⟩:=List.mem_ofFn.mp hv
    rw [←hi]
    exact actualPostWickWordL1_le432 D SLog mult Bset Kset O _
  rw [actualPostWickNumericalProductFactor432,actualPostWickNumericalProductFactor432]
  change t*actualExteriorL1 ((∏i:Pos,x i) • B-(∏i:Pos,y i) • B)≤_
  rw [←sub_smul,actualExteriorL1_smul']
  have h0 := actualFiniteProductDifferenceReserve432 (Finset.univ:Finset Pos) x y
    (fun i=>‖y i‖*w i) (fun i=>‖x i-y i‖*w i) t ht
    (fun i=>le_mul_of_one_le_right (norm_nonneg _) (actualPostWickPhysicalWeightGE432 D SLog mult Bset Kset O (key i) wD wS))
    (fun i=>le_mul_of_one_le_right (norm_nonneg _) (actualPostWickPhysicalWeightGE432 D SLog mult Bset Kset O (key i) wD wS))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (norm_nonneg _)) (by linarith)).trans
    (by rwa [mul_one])

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPostWickNumericalProductDifference432
