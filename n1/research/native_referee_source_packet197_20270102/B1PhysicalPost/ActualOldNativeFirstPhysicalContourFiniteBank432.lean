import ActualOldNativeRootLogPathRead432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {I Read:Type}
variable {n m:ℕ}[NeZero n][NeZero m]
local instance b1RootContourCompressionDecEq:DecidableEq (ActualOldNativeSpinCompression432 n m):=Classical.decEq _
def actualOldNativePostFlatHeldPair432:ActualOldNativeHeldPair432 n m:=
  ⟨fun _=>1,fun _=>1,fun _=>1,fun _=>1⟩

variable (L:ℕ)(hL:0<L)(hn:n=L*m)(p:ActualOldNativeHeldPair432 n m)
variable (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF:Link n→List Read)(readC:Link m→List Read)

def actualOldNativeFirstRootContourFamily432(z:ℂ):ActualOldNativeRootContourFamily432 (ActualOldNativeSpinCompression432 n m) Read where
  bank ζ:=actualOldNativeFirstAlignedResolvent432 L hL hn p cutF cutC η K a readX readF readC z ζ
  shape ζ:=actualOldNativeFirstResolventShape432 L hL hn p p cutF cutC η K a readX readF readC z z 0 ζ

def actualOldNativeFirstRootContourFlat432:ActualOldNativeRootContourFamily432 (ActualOldNativeSpinCompression432 n m) Read:=
  actualOldNativeFirstRootContourFamily432 L hL hn actualOldNativePostFlatHeldPair432 cutF cutC η K a readX readF readC 0

def actualOldNativeFirstRootContourFlatMatch432(z:ℂ)(i:ActualOldNativeSpinCompression432 n m):
    ((actualOldNativeFirstRootContourFamily432 L hL hn p cutF cutC η K a readX readF readC z).bank 0).Path i i≃
      ((actualOldNativeFirstRootContourFlat432 L hL hn cutF cutC η K a readX readF readC).bank 0).Path i i:=
  (actualOldNativeFirstResolventShape432 L hL hn p actualOldNativePostFlatHeldPair432 cutF cutC η K a readX readF readC z 0 0 0).shape i i

def actualOldNativeCompressionRootParent432(L:ℕ)(i:ActualOldNativeSpinCompression432 n m):NativeSite m:=
  match i with
  | .inl f=>nativeCenteredParent (m:=m) L f.val.1
  | .inr g=>toNativeSite g.val.1

def actualOldNativeCompressionScalarAnchor432(L:ℕ)(i:ActualOldNativeSpinCompression432 n m):
    (NativeSite m×Fin 4)×Fin 3:=
  ((actualOldNativeCompressionRootParent432 L i,0),0)

abbrev ActualOldNativePhysicalContourRootKey432(A:ActualOldNativeRootContourFamily432 I Read):=
  Σi:I,(A.bank 0).Path i i

open OriginalActualCompletePathMatrix948
def actualOldNativePhysicalContourFiniteBank432
    (raw flat:ActualOldNativeRootContourFamily432 (ActualOldNativeSpinCompression432 n m) Read)
    (matchPath:∀i,(raw.bank 0).Path i i≃(flat.bank 0).Path i i)
    (L:ℕ)(lo hi:ℝ)(keep:Finset (ActualOldNativePhysicalContourRootKey432 raw)):
    PathMatrix ((NativeSite m×Fin 4)×Fin 3) ((NativeSite m×Fin 4)×Fin 3) where
  Path i j:={p:keep // i=j ∧ actualOldNativeCompressionScalarAnchor432 L p.val.1=i}
  finite _ _:=by classical infer_instance
  coef _ _ p:=actualOldNativeRootLogPathDifference432 raw flat matchPath lo hi p.val.val.1 p.val.val.2
  weight _ _ p:=(raw.bank 0).weight p.val.val.1 p.val.val.1 p.val.val.2
  weight_nonneg _ _ p:=(raw.bank 0).weight_nonneg p.val.val.1 p.val.val.1 p.val.val.2

def actualOldNativeFirstPhysicalContourFiniteBank432
    (z:ℂ)(lo hi:ℝ)(keep:Finset (ActualOldNativePhysicalContourRootKey432
      (actualOldNativeFirstRootContourFamily432 L hL hn p cutF cutC η K a readX readF readC z))):
    PathMatrix ((NativeSite m×Fin 4)×Fin 3) ((NativeSite m×Fin 4)×Fin 3):=
  actualOldNativePhysicalContourFiniteBank432
    (actualOldNativeFirstRootContourFamily432 L hL hn p cutF cutC η K a readX readF readC z)
    (actualOldNativeFirstRootContourFlat432 L hL hn cutF cutC η K a readX readF readC)
    (actualOldNativeFirstRootContourFlatMatch432 L hL hn p cutF cutC η K a readX readF readC z)
    L lo hi keep
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstRootContourFamily432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstRootContourFlatMatch432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstPhysicalContourFiniteBank432
