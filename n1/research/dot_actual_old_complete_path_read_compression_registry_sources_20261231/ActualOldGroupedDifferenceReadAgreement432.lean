import ActualOldVariableMPrimitiveReadAgreement432
import ActualCountablePathReadAgreement432

/-! Exact actual grouped raw/flat path locality for compatible
compression residual, sharp ends and output graph. The flat
path is the same actual frozen flat source (explicit receipt).
Canonical comparison read list is used IN ADDITION to the
full raw operand path list. No second AP factor or new shape. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
variable {N M:ℕ+}{Read:Type}

theorem actualOldCanonicalReadCallback432
    (U V:Paper.GaugeField N)(x:Paper.Lattice N)
    (p:List XuGap.ActualNativeSignedRootedPredictor851.Step)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(agree:Read→Prop)
    (hmap:∀e,(∀r∈readMap e,agree r)→U e=V e)
    (h:∀r∈(actualOccupiedPaperReadList x p).flatMap readMap,agree r):
    actualOccupiedPaperTransport U x p=actualOccupiedPaperTransport V x p:=by
  apply actualOccupiedPaperTransportReads432
  intro e he
  apply hmap
  intro r hr
  exact h r (List.mem_flatMap.mpr ⟨e,he,hr⟩)

/-- Original paired compression residual raw-minus-flat grouping.
F,F' must have the same immutable flat coefficients on their
matched raw labels; this is literal equal fixed first shape
with the same zero-wave/free stationary data, not refitting. -/
def actualOldCompressionResidualReadAgreement432
    (F F':ActualCompressionRawFlatPaths (Read:=Read) (SpinCompression N M))
    (L:ℕ)(U V:Paper.GaugeField N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)(agree:Read→Prop)
    (hraw:ActualCountablePathReadAgreement432 F.raw F'.raw agree)
    (hflat:∀i j p,F.flat.coeff i j (F.shape i j p)=
      F'.flat.coeff i j (F'.shape i j (hraw.shape i j p)))
    (hmap:∀e,(∀r∈readMap e,agree r)→U e=V e):
    ActualCountablePathReadAgreement432
      (actualCompressionGroupedResidual F L U readMap a)
      (actualCompressionGroupedResidual F' L V readMap a) agree where
  shape:=hraw.shape
  sameLift:=hraw.sameLift
  sameReads i j p:=by
    simp only [actualCompressionGroupedResidual]
    rw [hraw.sameReads,hraw.sameLift]
  sameWeight i j p:=by
    simp only [actualCompressionGroupedResidual]
    rw [hraw.sameWeight,hraw.sameLift]
  coefficient i j p hp:=by
    have hR:=hraw.coefficient i j p
      (fun e he=>hp e (List.mem_append.mpr (Or.inl he)))
    have hT:=actualOldCanonicalReadCallback432 U V
      (actualSpinCompressionFineSite L i) (canonicalRoute (F.raw.lift i j p))
      readMap agree hmap (fun e he=>hp e (List.mem_append.mpr (Or.inr he)))
    simp only [actualCompressionGroupedResidual]
    rw [hflat,hR,hT,hraw.sameLift]

/-- Original sharp endpoint paired raw-minus-flat correction. -/
def actualOldGroupedEndReadAgreement432 {I J:Type}
    (A A' Flat Flat':ActualCountableColorPath I J Read)
    (shape:∀i j,A.Path i j≃Flat.Path i j)
    (shape':∀i j,A'.Path i j≃Flat'.Path i j)
    (site:I→Paper.Lattice N)(U V:Paper.GaugeField N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)(agree:Read→Prop)
    (hraw:ActualCountablePathReadAgreement432 A A' agree)
    (hflat:∀i j p,Flat.coeff i j (shape i j p)=
      Flat'.coeff i j (shape' i j (hraw.shape i j p)))
    (hmap:∀e,(∀r∈readMap e,agree r)→U e=V e):
    ActualCountablePathReadAgreement432
      (actualGroupedEndDifference A Flat shape site U readMap a)
      (actualGroupedEndDifference A' Flat' shape' site V readMap a) agree where
  shape:=hraw.shape
  sameLift:=hraw.sameLift
  sameReads i j p:=by simp only [actualGroupedEndDifference];rw [hraw.sameReads,hraw.sameLift]
  sameWeight i j p:=by simp only [actualGroupedEndDifference];rw [hraw.sameWeight,hraw.sameLift]
  coefficient i j p hp:=by
    have hR:=hraw.coefficient i j p
      (fun e he=>hp e (List.mem_append.mpr (Or.inl he)))
    have hT:=actualOldCanonicalReadCallback432 U V
      (site i) (canonicalRoute (A.lift i j p)) readMap agree hmap
      (fun e he=>hp e (List.mem_append.mpr (Or.inr he)))
    simp only [actualGroupedEndDifference]
    rw [hflat,hR,hT,hraw.sameLift]

/-- Actual output graph uses the physical coarse canonical route
with the exact divided lift. Same full raw selected labels. -/
def actualOldGroupedOutputGraphReadAgreement432
    (A A' Flat Flat':ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
    (shape:∀i j,A.Path i j≃Flat.Path i j)
    (shape':∀i j,A'.Path i j≃Flat'.Path i j)
    (L:ℕ)(U V:Paper.GaugeField M)
    (readMap:(Paper.Lattice M×Fin 4)→List Read)(a:ℝ)(agree:Read→Prop)
    (hraw:ActualCountablePathReadAgreement432 A A' agree)
    (hflat:∀i j p,Flat.coeff i j (shape i j p)=
      Flat'.coeff i j (shape' i j (hraw.shape i j p)))
    (hmap:∀e,(∀r∈readMap e,agree r)→U e=V e):
    ActualCountablePathReadAgreement432
      (actualColorGroupedOutputGraph A Flat shape L U readMap a)
      (actualColorGroupedOutputGraph A' Flat' shape' L V readMap a) agree where
  shape:=hraw.shape
  sameLift:=hraw.sameLift
  sameReads i j p:=by
    simp only [actualColorGroupedOutputGraph]
    rw [hraw.sameReads,hraw.sameLift]
  sameWeight i j p:=by
    simp only [actualColorGroupedOutputGraph]
    rw [hraw.sameWeight,hraw.sameLift]
  coefficient i j p hp:=by
    have hR:=hraw.coefficient i j p
      (fun e he=>hp e (List.mem_append.mpr (Or.inl he)))
    have hT:=actualOldCanonicalReadCallback432 U V i.1
      (canonicalRoute (fun μ=>A.lift i j p μ/(L:ℤ))) readMap agree hmap
      (fun e he=>hp e (List.mem_append.mpr (Or.inr he)))
    simp only [actualColorGroupedOutputGraph]
    rw [hflat,hR,hT,hraw.sameLift]

end
end Step17Source.Occupied.Marked
