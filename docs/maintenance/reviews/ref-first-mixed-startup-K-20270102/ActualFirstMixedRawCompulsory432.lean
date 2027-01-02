import B7ActualOldTopCompulsoryOwnerRows432
import ActualFirstSignedPhysicalStoredRead432
import Step05ActualFirstRawTopWilsonC3C4Initializer432

/-! Original same-level compulsory row source on the true
raw hard-fine 2N lattice. The retained spin lattice is not
used for raw failed face geometry. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Classical BigOperators
variable (N:ℕ+)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualFirstRawTopPullField432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (U:Config (N*2).val)(h:ActualFirstSignedChannel432):Paper.GaugeField (N*2):=
  actualFirstSignedFinePullFieldAt432 N h (cutN+1) (actualNativeFieldToPaper (N*2) cutF U)

/-- Literal mixed raw affine odd pivot and lower corner for
each reflected positive face. Same true raw native cutF. -/
def actualFirstRawTopPhysicalFace432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (h:ActualFirstSignedChannel432)(p:ActualOrdinarySclFace432 (N*2)):
    OldPlaquetteIndex (N*2).val:=
  let μ:=orderedFaceAxis p.2 0
  let ν:=orderedFaceAxis p.2 1
  let i:=h.1 μ
  let j:=h.1 ν
  let root:=actualFirstSignedFineSiteAt432 N h (cutN+1) p.1
  let lower:=root-(if h.2 μ then 0 else Paper.unitStep i)-
    (if h.2 ν then 0 else Paper.unitStep j)
  ((siteEquiv (N*2) cutF).symm lower,min i j,max i j)

def actualFirstRawTopFailedQueries432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (U:Config (N*2).val)(h:ActualFirstSignedChannel432)(t rsel:ℝ)
    (p:ActualOrdinarySclFace432 (N*2)):Finset (ActualOrdinarySclFace432 (N*2)):=
  (actualOrdinarySclSelectorQueries432 t rsel p).filter fun q=>
    t*Real.exp ((actualOrdinarySclFaceDistance432 p q:ℝ)/rsel)<
      actualOrdinarySclFaceChord432 (actualFirstRawTopPullField432 N cutF cutN U h) q

theorem actualFirstRawTopFailedQueriesNonempty432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (U:Config (N*2).val)(h:ActualFirstSignedChannel432)(t rsel:ℝ)
    (p:ActualOrdinarySclFace432 (N*2))
    (hf:actualOrdinarySclSelector432 (actualFirstRawTopPullField432 N cutF cutN U h) t rsel p=false):
    (actualFirstRawTopFailedQueries432 N cutF cutN U h t rsel p).Nonempty:=by
  by_contra! hnone
  have hall:∀q∈actualOrdinarySclSelectorQueries432 t rsel p,
      actualOrdinarySclFaceChord432 (actualFirstRawTopPullField432 N cutF cutN U h) q≤
        t*Real.exp ((actualOrdinarySclFaceDistance432 p q:ℝ)/rsel):=by
    intro q hq
    by_contra! hh
    exact hnone ⟨q,Finset.mem_filter.mpr ⟨hq,hh⟩⟩
  have ht:actualOrdinarySclSelector432 (actualFirstRawTopPullField432 N cutF cutN U h) t rsel p=true:=
    (actualOrdinarySclSelectorFinite432 _ t rsel p).mpr hall
  rw [hf] at ht
  contradiction

/-- Exact physical receipts: the signed lower face has original
raw chord; all genuine failed queries lie in same selected
initial raw owner by original halo geometry. No arbitrary
owner from row p. The proof bound is in companion note. -/
structure ActualFirstRawTopCompulsoryReceipt432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(U:Config (N*2).val)
    (t rsel:ℝ)(halo:ℕ) where
  mappedFailed:∀h p q,q∈actualFirstRawTopFailedQueries432 N cutF cutN U h t rsel p→
    actualFirstRawTopPhysicalFace432 N cutF cutN h q∈actualOldStartupFailed432 t U
  coherent:∀h p q q'
    (hq:q∈actualFirstRawTopFailedQueries432 N cutF cutN U h t rsel p)
    (hq':q'∈actualFirstRawTopFailedQueries432 N cutF cutN U h t rsel p),
    (actualOldStartupFlagGeometry432 t U halo).owner432
      (actualFirstRawTopPhysicalFace432 N cutF cutN h q)
      (actualOldTopFailedTouched432 U t _ (mappedFailed h p q hq))=
    (actualOldStartupFlagGeometry432 t U halo).owner432
      (actualFirstRawTopPhysicalFace432 N cutF cutN h q')
      (actualOldTopFailedTouched432 U t _ (mappedFailed h p q' hq'))

def actualFirstRawTopCompulsoryOwner432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(U:Config (N*2).val)
    (t rsel:ℝ)(halo:ℕ)(Q:ActualFirstRawTopCompulsoryReceipt432 N cutF cutN U t rsel halo)
    (h:ActualFirstSignedChannel432)(p:ActualOrdinarySclFace432 (N*2))
    (hf:actualOrdinarySclSelector432 (actualFirstRawTopPullField432 N cutF cutN U h) t rsel p=false):
    (actualOldStartupFlagGeometry432 t U halo).Owner432:=
  let hn:=actualFirstRawTopFailedQueriesNonempty432 N cutF cutN U h t rsel p hf
  let q:=Classical.choose hn
  (actualOldStartupFlagGeometry432 t U halo).owner432
    (actualFirstRawTopPhysicalFace432 N cutF cutN h q)
    (actualOldTopFailedTouched432 U t _ (Q.mappedFailed h p q (Classical.choose_spec hn)))

variable (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(U:Config (N*2).val)
variable (t rsel:ℝ)(halo:ℕ)(Q:ActualFirstRawTopCompulsoryReceipt432 N cutF cutN U t rsel halo)
variable {K:Type}(R:ActualOldMergedSelectedKRoster432 (actualOldStartupFlagGeometry432 t U halo) K)

def actualFirstRawTopCompulsoryRows432 (i:K):
    Finset (ActualFirstSignedChannel432×ActualOrdinarySclFace432 (N*2)):=by
  classical
  exact Finset.univ.filter fun q=>∃hf:actualOrdinarySclSelector432
    (actualFirstRawTopPullField432 N cutF cutN U q.1) t rsel q.2=false,
    actualFirstRawTopCompulsoryOwner432 N cutF cutN U t rsel halo Q q.1 q.2 hf∈R.members i

/-- Exact raw compulsory negative Wilson residual list;
one signed channel factor 1/384. Bare history [] from same
actual raw hard fine row constants, not retained hard pole. -/
def actualFirstRawTopCompulsoryExponent432
    (row:ActualOrdinaryRowConstants)(bf:ℝ)(ζ:ℂ)(i:K):List ℂ:=
  (actualFirstRawTopCompulsoryRows432 N cutF cutN U t rsel halo Q R i).toList.map (fun q=>
    -ζ*(1/384:ℂ)*(actualOldTopWilsonResidualRow432 row bf t rsel
      (actualFirstRawTopPullField432 N cutF cutN U q.1) q.2:ℂ))

end Step17Source.Occupied.Marked
