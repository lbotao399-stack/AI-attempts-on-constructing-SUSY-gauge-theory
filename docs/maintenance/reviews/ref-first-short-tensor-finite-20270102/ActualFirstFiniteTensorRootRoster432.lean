import ActualFirstFiniteTensorSurgery432
import ActualFirstRawTopFiniteFRegistry432

/-! Exact structural roster of finite T0 and C_j coefficients
before choosing physical owner, preserving all zero labels.
The complete translation-family polynomial source must be the
actual literal F/C and generated degree-four templates. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01
open scoped Classical BigOperators

abbrev ActualFirstCanonicalTensorKey432 (k:ℕ):=
  ActualStationaryLaurentExponent432 k×(Fin (k+1)→ActualStationaryPlane)

def actualFirstCanonicalTensorKeep432(k B:ℕ):Finset (ActualFirstCanonicalTensorKey432 k):=
  (actualFirstLaurentBox432 k B).product Finset.univ

def actualFirstCanonicalTensorType432 {k:ℕ}(a:ActualFirstCanonicalTensorKey432 k):
    Fin (k+1)→Finset (Fin 4):=
  fun j=>{(a.2 j).val.1,(a.2 j).val.2}

def actualFirstCanonicalTensorPosition432 {k:ℕ}(a:ActualFirstCanonicalTensorKey432 k):
    Fin (k+1)→LiftVector:=
  Fin.lastCases 0 (fun j μ=>a.1 (j,μ))

/-- The actual whole C_j exterior-slot coefficient roster:
one three-form at slot, all others two-forms. Keep every
axis in the active triple and both shift branches. -/
def actualFirstNullTypeKeep432(k:ℕ)(slot:RawTopNullSlot432 k):
    Finset (Fin (k+1)→Finset (Fin 4)):=
  Finset.univ.filter (fun S=>
    (S (rawTopNullPhysicalSlot432 k slot)).card=3∧
    ∀j, j≠rawTopNullPhysicalSlot432 k slot→(S j).card=2)

def actualFirstNullTicketKeep432(k B:ℕ):Finset (ActualRawTopNullShiftTicket432 k):=by
  classical
  exact Finset.univ.biUnion (fun slot:RawTopNullSlot432 k=>
    (actualFirstLaurentBox432 k B).biUnion (fun z=>
      (actualFirstNullTypeKeep432 k slot).attach.biUnion (fun S=>
        (S.val (rawTopNullPhysicalSlot432 k slot)).attach.biUnion (fun i=>
          (Finset.univ:Finset Bool).image (fun shifted=>
            ⟨slot,z,S.val,i.val,i.property,(Finset.mem_filter.mp S.property).2.1,shifted⟩)))))

/-- Complete physical template collection: use actual weighted
signed F and C polynomial templates, and true root reindex
bijection on full translated short roster. The already
H-weighted polynomial bank is multiplied by -z only later. -/
def actualFirstCollectedTemplateTensor432 {A:Type*}{k:ℕ}
    (keep:Finset A)(P:A→RawTopP432)(c:Fin (k+1)→Fin 3):
    ActualStationaryTensorExterior432 k:=
  fun n S=>∑a∈keep,actualRawTopCollectedCanonical432 (P a) c n S

/-- Actual cubic reroot/route raised quartic collection before
null-Bianchi raised quartic. Finite numbered g includes all
algebraic multiplicity; original complete structural reads
are kept even if corresponding tensor coefficients vanish. -/
def actualFirstCubicRaisedTensor432 {A:Type*}
    (keep:Finset A)(P:A→RawTopP432)(c:Fin 4→Fin 3):
    ActualStationaryTensorExterior432 3:=
  fun n S=>∑a∈keep,∑g∈actualRawTopNumberedGeometries432 3 (P a),
    actualRawTopCollectedCanonical432 (actualRawTopCubicRouteRaisedPoly432 (P a) g) c n S

/-- Actual T0 coefficient values from finite complete detector.
C_j numeric values use the same original C_j finite recursion,
not a separately fitted coefficient. -/
def actualFirstT03Tensor432(B:ℕ)(C:(Fin 3→Fin 3)→ActualStationaryTensorExterior432 2)
    (a:ActualFirstCanonicalTensorKey432 2)(c:Fin 3→Fin 3):ℝ:=
  actualFirstFiniteSmallC3432 B (C c) a.1 (actualFirstCanonicalTensorType432 a)

def actualFirstT04Tensor432(B:ℕ)(C:(Fin 4→Fin 3)→ActualStationaryTensorExterior432 3)
    (a:ActualFirstCanonicalTensorKey432 3)(c:Fin 4→Fin 3):ℝ:=
  actualFirstFiniteSmallC4432 B (C c) a.1 (actualFirstCanonicalTensorType432 a)

def actualFirstC3NullTicketCoefficient432(B:ℕ)
    (C:(Fin 3→Fin 3)→ActualStationaryTensorExterior432 2)
    (a:ActualRawTopNullShiftTicket432 2)(c:Fin 3→Fin 3):ℝ:=
  let T:=C c
  let N:=actualOldTopShortTensorSub432 T (actualFirstFiniteSmallC3432 B T)
  let K:=actualFirstFiniteC3Null432 (64*(B+3)+18) N
  let P:=match a.slot with
    | none=>K.c2
    | some i=>if i=0 then K.c0 else K.c1
  P a.z a.types

def actualFirstC4NullTicketCoefficient432(B:ℕ)
    (C:(Fin 4→Fin 3)→ActualStationaryTensorExterior432 3)
    (a:ActualRawTopNullShiftTicket432 3)(c:Fin 4→Fin 3):ℝ:=
  let T:=C c
  let N:=actualOldTopShortTensorSub432 T (actualFirstFiniteSmallC4432 B T)
  let K:=actualFirstFiniteC4Null432 (64*(B+4)+18) N
  let P:=match a.slot with
    | none=>K.c3
    | some i=>if i=0 then K.c0 else if i=1 then K.c1 else K.c2
  P a.z a.types


/-- Exact sorted positive face decoder and sorted cube decoder
on the actual four-axis finite type. No arbitrary axis choice. -/
theorem actualFirstFaceTypeExists432:
    ∀S:Finset (Fin 4),S.card=2→∃p:ActualStationaryPlane,S={p.val.1,p.val.2}:=by decide

def actualFirstFaceType432 (S:Finset (Fin 4))(h:S.card=2):ActualStationaryPlane:=
  Classical.choose (actualFirstFaceTypeExists432 S h)

theorem actualFirstFaceTypeExact432 (S:Finset (Fin 4))(h:S.card=2):
    S={(actualFirstFaceType432 S h).val.1,(actualFirstFaceType432 S h).val.2}:=
  Classical.choose_spec (actualFirstFaceTypeExists432 S h)

abbrev ActualFirstSortedCube432:Type:=
  {a:Fin 4×Fin 4×Fin 4//a.1<a.2.1∧a.2.1<a.2.2}

theorem actualFirstCubeTypeExists432:
    ∀S:Finset (Fin 4),S.card=3→∃p:ActualFirstSortedCube432,S={p.val.1,p.val.2.1,p.val.2.2}:=by decide

def actualFirstCubeType432 (S:Finset (Fin 4))(h:S.card=3):ActualFirstSortedCube432:=
  Classical.choose (actualFirstCubeTypeExists432 S h)

/-- A cube word key is the original C_j label and one of
eight word indices, NOT one per six shift tickets. -/
structure ActualFirstNullCubeKey432(k:ℕ) where
  slot:RawTopNullSlot432 k
  z:ActualStationaryLaurentExponent432 k
  types:Fin (k+1)→Finset (Fin 4)
  three:(types (rawTopNullPhysicalSlot432 k slot)).card=3
  others:∀j,j≠rawTopNullPhysicalSlot432 k slot→(types j).card=2
  word:ActualOldCubeCorrectionKey432

def actualFirstNullCubeKeep432(k B:ℕ):Finset (ActualFirstNullCubeKey432 k):=by
  classical
  exact Finset.univ.biUnion (fun slot:RawTopNullSlot432 k=>
    (actualFirstLaurentBox432 k B).biUnion (fun z=>
      (actualFirstNullTypeKeep432 k slot).attach.biUnion (fun S=>
        (Finset.univ:Finset ActualOldCubeCorrectionKey432).image (fun w=>
          ⟨slot,z,S.val,(Finset.mem_filter.mp S.property).2.1,
            (Finset.mem_filter.mp S.property).2.2,w⟩))))

def actualFirstCubeOtherFaces432 {k:ℕ}(q:ActualFirstNullCubeKey432 k):
    Fin (k+1)→ActualStationaryPlane:=
  fun j=>if h:j=rawTopNullPhysicalSlot432 k q.slot then
    ⟨(0,1),by decide⟩
  else actualFirstFaceType432 (q.types j) (q.others j h)

/-- Exact C_j cube word coefficient; no factor 6. This
matches the shift ticket coefficient on the same slot,z,types. -/
def actualFirstC3CubeCoefficient432(B:ℕ)
    (C:(Fin 3→Fin 3)→ActualStationaryTensorExterior432 2)
    (a:ActualFirstNullCubeKey432 2)(c:Fin 3→Fin 3):ℝ:=
  let T:=C c
  let N:=actualOldTopShortTensorSub432 T (actualFirstFiniteSmallC3432 B T)
  let K:=actualFirstFiniteC3Null432 (64*(B+3)+18) N
  let P:=match a.slot with
    | none=>K.c2
    | some i=>if i=0 then K.c0 else K.c1
  P a.z a.types

def actualFirstC3CubeRaisedPoly432(B:ℕ)
    (C:(Fin 3→Fin 3)→ActualStationaryTensorExterior432 2)
    (q:ActualFirstNullCubeKey432 2):RawTopP432:=
  let j:=rawTopNullPhysicalSlot432 2 q.slot
  let a:=actualFirstCubeType432 (q.types j) q.three
  actualRawTopNullCubeWordPoly432 j (Fin.lastCases 0 (fun i μ=>q.z (i,μ)))
    (actualFirstCubeOtherFaces432 q) a.val.1 a.val.2.1 a.val.2.2 a.property.1 a.property.2
    q.word (actualFirstC3CubeCoefficient432 B C q)

/-- Exact physical B4 includes original homogeneous degree4,
cubic route-generated degree4 and all genuine C_j null path
and cube raised quartics; T03 retained full and separately.
The signed shifted path decoder records all physical face
types and true integer lifts. -/
def actualFirstNullC3RaisedTensor432(B:ℕ)
    (C:(Fin 3→Fin 3)→ActualStationaryTensorExterior432 2)
    (keep:Finset (ActualRawTopNullShiftTicket432 2))
    (F:∀a∈keep,ActualRawTopNullPhysicalFaces432 a)
    (hLift:∀a (ha:a∈keep),∀j,SameLift
      (actualRawTopNullCanonicalPath432 a j) (actualRawTopNullCubePath432 a j))
    (cubeKeep:Finset (ActualFirstNullCubeKey432 2))
    (c:Fin 4→Fin 3):ActualStationaryTensorExterior432 3:=
  fun n S=> (∑a∈keep.attach,actualRawTopCollectedCanonical432
    (actualRawTopNullPathDeltaPoly432 a.val (F a.val a.property)
      (actualFirstC3NullTicketCoefficient432 B C a.val) (hLift a.val a.property)) c n S)+
    ∑q∈cubeKeep,actualRawTopCollectedCanonical432
      (actualFirstC3CubeRaisedPoly432 B C q) c n S

end Step17Source.Occupied.Marked
