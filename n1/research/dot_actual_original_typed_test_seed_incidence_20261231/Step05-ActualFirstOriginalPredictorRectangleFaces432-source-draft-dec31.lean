import Step05ActualFirstOriginalPossibleStencilParser432
import ActualFirstVariableSameXBank432
import Mathlib.Tactic

/-! Exact original predictor proof-fill test roster from the finite
coordinate hull of its registered actual D_y/centered-block/connector
vertices. All original labels F are retained. The hard2 four tile
bases are the literal odd-site map, with the same source lift. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualReplicaPlaquette851
abbrev PredictorLift432:=Fin 4→ℤ

def actualPredictorLiftStep432 (x:PredictorLift432)(i:Fin 4):PredictorLift432:=
  fun j=>x j+if j=i then 1 else 0

def actualPredictorRectangleVertices432 (lo hi:PredictorLift432):
    Finset PredictorLift432:=by
  classical
  exact ((Finset.Icc (lo 0) (hi 0)).product
    ((Finset.Icc (lo 1) (hi 1)).product
      ((Finset.Icc (lo 2) (hi 2)).product (Finset.Icc (lo 3) (hi 3))))).image
    (fun x j=>![x.1,x.2.1,x.2.2.1,x.2.2.2] j)

theorem actualPredictorRectangleVertices_mem432 (lo hi x:PredictorLift432):
    x∈actualPredictorRectangleVertices432 lo hi↔∀j,lo j≤x j∧x j≤hi j:=by
  classical
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hx
    simp only [Finset.mem_product,Finset.mem_Icc] at hv
    intro j
    fin_cases j <;> simp_all
  · intro hx
    apply Finset.mem_image.mpr
    refine ⟨(x 0,x 1,x 2,x 3),?_,?_⟩
    · simp only [Finset.mem_product,Finset.mem_Icc]
      exact ⟨hx 0,hx 1,hx 2,hx 3⟩
    · funext j
      fin_cases j <;> rfl

/-- Tight coordinate hull of the actual finite original registered
vertices (both retained centered blocks, both original patches and all
actual sample/guard path vertices). The vertex roster is nonempty:
the tested stored link has endpoints. -/
def actualPredictorHullLo432 (S:Finset PredictorLift432)(hS:S.Nonempty):
    PredictorLift432:=fun j=>(S.image fun x=>x j).min' (hS.image _)

def actualPredictorHullHi432 (S:Finset PredictorLift432)(hS:S.Nonempty):
    PredictorLift432:=fun j=>(S.image fun x=>x j).max' (hS.image _)

def actualPredictorHullVertices432 (S:Finset PredictorLift432)(hS:S.Nonempty):
    Finset PredictorLift432:=
  actualPredictorRectangleVertices432 (actualPredictorHullLo432 S hS)
    (actualPredictorHullHi432 S hS)

theorem actualPredictorHullVertices_contains432 (S:Finset PredictorLift432)
    (hS:S.Nonempty):S⊆actualPredictorHullVertices432 S hS:=by
  classical
  intro x hx
  apply (actualPredictorRectangleVertices_mem432 _ _ _).mpr
  intro j
  have hm:x j∈S.image (fun x=>x j):=Finset.mem_image.mpr ⟨x,hx,rfl⟩
  exact ⟨Finset.min'_le _ _ hm,Finset.le_max' _ _ hm⟩

/-- Original chosen odd centered patch, with actual recorded half-side
d. The original D_y is supplied by its recorded d, not reselected.
The centered block uses d=(L-1)/2. -/
def actualPredictorCenteredLiftPatch432 (root:PredictorLift432)(d:ℕ):
    Finset PredictorLift432:=
  actualPredictorRectangleVertices432
    (fun j=>root j-(d:ℤ)) (fun j=>root j+(d:ℤ))

/-- True positive coarse connector offset x→x+L e_i. Every sample
is retained in its actual ordered offset roster; the geometry union
does not replace or merge its probability label. -/
def actualPredictorLiftConnectorVertices432 (x:PredictorLift432)(L:ℕ)(i:Fin 4):
    Finset PredictorLift432:=by
  classical
  exact (Finset.range (L+1)).image
    (fun k j=>x j+if j=i then (k:ℤ) else 0)

theorem actualPredictorLiftConnectorVertices_mem432 (x:PredictorLift432)
    (L:ℕ)(i:Fin 4)(k:ℕ)(hk:k≤L):
    (fun j=>x j+if j=i then (k:ℤ) else 0)∈
      actualPredictorLiftConnectorVertices432 x L i:=by
  classical
  exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩

/-- Literal finite geometry union for one actual crossing. Patch
half-sides and actual ordered connector offsets are read from the
original fixed site/bond data. Additional actual selected route/test
vertices are kept, never inferred from numerical output. -/
def actualPredictorCrossingGeometry432 {I:Type*}[Fintype I]
    (root:PredictorLift432)(L dleft dright:ℕ)(i:Fin 4)
    (offset:I→PredictorLift432)(extra:Finset PredictorLift432):
    Finset PredictorLift432:=by
  classical
  let root':PredictorLift432:=fun j=>root j+if j=i then (L:ℤ) else 0
  exact actualPredictorCenteredLiftPatch432 root ((L-1)/2)∪
    actualPredictorCenteredLiftPatch432 root' ((L-1)/2)∪
    actualPredictorCenteredLiftPatch432 root dleft∪
    actualPredictorCenteredLiftPatch432 root' dright∪
    (Finset.univ.biUnion fun k:I=>actualPredictorLiftConnectorVertices432
      (fun j=>root j+offset k j) L i)∪extra

/-- Use literal repeated J-fold actual smoothing-offset type and
exact centered displacement, without deduplicating sample weights. -/
def actualFirstOriginalPredictorCrossingGeometry432
    (root:PredictorLift432)(L J dleft dright:ℕ)(i:Fin 4)
    (extra:Finset PredictorLift432):Finset PredictorLift432:=
  actualPredictorCrossingGeometry432 root L dleft dright i
    (actualFirstVariableOffset L J) extra

def actualPredictorLiftFaceInside432 (V:Finset PredictorLift432)
    (x:PredictorLift432)(i j:Fin 4):Prop:=
  i≠j ∧ x∈V ∧ actualPredictorLiftStep432 x i∈V ∧
    actualPredictorLiftStep432 x j∈V ∧
    actualPredictorLiftStep432 (actualPredictorLiftStep432 x i) j∈V

/-- Literal hard fine odd-site map and both tile offsets. -/
def actualPredictorHardTileBase432 (x:PredictorLift432)(i j:Fin 4)
    (a b:Fin 2):PredictorLift432:=
  fun k=>2*x k+1+(if k=i then (a.val:ℤ) else 0)+
    (if k=j then (b.val:ℤ) else 0)

def actualPredictorLiftPhysical432 (n:ℕ)(x:PredictorLift432):NativeSite n:=
  fun j=>(x j:ZMod n)

/-- Exact cut-aware physical hard tile. The simple lifted odd map
above is a coordinate description only in aligned cuts; actual
native parser uses the literal Paper fineSite and both cut
equivalences, so arbitrary AP/native indexing is not shifted. -/
def actualPredictorHardTilePhysical432 (N:ℕ+)
    (cutMid:Paper.Lattice N)(cutFine:Paper.Lattice (N*2))
    (x:PredictorLift432)(i j:Fin 4)(a b:Fin 2):NativeSite (N*2).val:=by
  letI : NeZero N.val:=⟨N.ne_zero⟩
  letI : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
  let mid:=siteEquiv N cutMid (fromNativeSite (actualPredictorLiftPhysical432 N.val x))
  let base:=Paper.fineSite mid
  let u:=if a.val=0 then base else base+Paper.unitStep i
  let v:=if b.val=0 then u else u+Paper.unitStep j
  exact toNativeSite ((siteEquiv (N*2) cutFine).symm v)

variable {n m:ℕ}[NeZero n][NeZero m]
variable {F B C K:Type*}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
variable (X:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))

/-- The original F label parser for ALL fine hard tiles of actual
MID rectangle weak proof faces. Positive orientation matches stored
original F labels; any reversed orientation with same base is kept. -/
def actualOriginalPredictorFineRectangleTests432 (V:Finset PredictorLift432):Finset F:=by
  classical
  exact Finset.univ.filter fun p=>∃x∈V,∃i j:Fin 4,
    actualPredictorLiftFaceInside432 V x i j ∧
    ((X.fμ p=i ∧ X.fν p=j)∨(X.fμ p=j ∧ X.fν p=i)) ∧
    ∃a b:Fin 2,toNativeSite (X.fx p)=
      actualPredictorLiftPhysical432 n (actualPredictorHardTileBase432 x i j a b)

theorem actualOriginalPredictorFineRectangleTest_mem432
    (V:Finset PredictorLift432)(x:PredictorLift432)(i j:Fin 4)
    (hFace:actualPredictorLiftFaceInside432 V x i j)
    (a b:Fin 2)(p:F)
    (hDir:(X.fμ p=i ∧ X.fν p=j)∨(X.fμ p=j ∧ X.fν p=i))
    (hBase:toNativeSite (X.fx p)=
      actualPredictorLiftPhysical432 n (actualPredictorHardTileBase432 x i j a b)):
    p∈actualOriginalPredictorFineRectangleTests432 X V:=by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hFace.2.1,i,j,hFace,hDir,a,b,hBase⟩

section HardCut
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (Y:Input (n:=(N*2).val)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
variable (cutMid:Paper.Lattice N)(cutFine:Paper.Lattice (N*2))

def actualOriginalPredictorFineRectangleCutTests432 (V:Finset PredictorLift432):Finset F:=by
  classical
  exact Finset.univ.filter fun p=>∃x∈V,∃i j:Fin 4,
    actualPredictorLiftFaceInside432 V x i j ∧
    ((Y.fμ p=i ∧ Y.fν p=j)∨(Y.fμ p=j ∧ Y.fν p=i)) ∧
    ∃a b:Fin 2,toNativeSite (Y.fx p)=
      actualPredictorHardTilePhysical432 N cutMid cutFine x i j a b

theorem actualOriginalPredictorFineRectangleCutTest_mem432
    (V:Finset PredictorLift432)(x:PredictorLift432)(i j:Fin 4)
    (hFace:actualPredictorLiftFaceInside432 V x i j)(a b:Fin 2)(p:F)
    (hDir:(Y.fμ p=i ∧ Y.fν p=j)∨(Y.fμ p=j ∧ Y.fν p=i))
    (hBase:toNativeSite (Y.fx p)=
      actualPredictorHardTilePhysical432 N cutMid cutFine x i j a b):
    p∈actualOriginalPredictorFineRectangleCutTests432 N Y cutMid cutFine V:=by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hFace.2.1,i,j,hFace,hDir,a,b,hBase⟩
end HardCut

/-- For every actual selected original coarse predictor bond, retain
all original B labels of that positive physical bond. The set of
bonds comes from the actual root/connector/negative guard roster. -/
def actualOriginalPredictorNoiseTests432 (R:Finset (Link m)):Finset B:=by
  classical
  exact Finset.univ.filter fun b=>X.bond b∈R

theorem actualOriginalPredictorNoiseTests_mem432 (R:Finset (Link m))(b:B)
    (hb:X.bond b∈R):b∈actualOriginalPredictorNoiseTests432 X R:=by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩

/-- Actual original coarse nondegenerate face labels in the true
registered coarse neighbor/repair guard rectangle. Never hard lift
coarse faces and never infer a new coarse window from equality. -/
def actualOriginalPredictorCoarseRectangleTests432 (V:Finset PredictorLift432):Finset C:=by
  classical
  exact Finset.univ.filter fun p=>∃x∈V,∃i j:Fin 4,
    actualPredictorLiftFaceInside432 V x i j ∧
    toNativeSite (X.cx p)=actualPredictorLiftPhysical432 m x ∧
    ((X.cμ p=i ∧ X.cν p=j)∨(X.cμ p=j ∧ X.cν p=i))

theorem actualOriginalPredictorCoarseRectangleTest_mem432
    (V:Finset PredictorLift432)(x:PredictorLift432)(i j:Fin 4)
    (hFace:actualPredictorLiftFaceInside432 V x i j)(p:C)
    (hBase:toNativeSite (X.cx p)=actualPredictorLiftPhysical432 m x)
    (hDir:(X.cμ p=i ∧ X.cν p=j)∨(X.cμ p=j ∧ X.cν p=i)):
    p∈actualOriginalPredictorCoarseRectangleTests432 X V:=by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hFace.2.1,i,j,hFace,hBase,hDir⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOriginalPredictorFineRectangleTest_mem432
