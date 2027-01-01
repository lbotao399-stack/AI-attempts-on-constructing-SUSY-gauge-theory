import B7ActualOldTopCanonicalRouteCorrection432
import B7ActualOldTopCompulsoryOwnerRows432

/-! Actual OLD unmarked kept-row labelled source, primary
(16.4). Compose true cube and true canonical-route edit
tickets into actual k_rem labels, then local quartic / cross /
ordered square terms before local short curvature conversion.
Each retained label has actual raw value and full numerical
stored reads; original selector and mask guards carried
explicitly. Long scalar E/flag split is direct; no claim
native full countable sum or short conversion population.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualMicroscopicRowsU01
open scoped BigOperators Matrix

/-- Actual generated old top correction labels. Route
tickets use their actual ordered chain index, not arbitrary
invented path pair; equal numeric values remain distinct. -/
inductive ActualOldTopRemainderKey432
  | cube (q:ActualOldTopCubeConvolutionKey432)
  | route (q:ActualOldTopPhiLeafKey432)
      (i:Fin (actualOldTopChainTickets432 (actualOldTopPhiLeafSwapChain432 q)).length)

def actualOldTopRouteKeyTicket432(q:ActualOldTopPhiLeafKey432)
    (i:Fin (actualOldTopChainTickets432 (actualOldTopPhiLeafSwapChain432 q)).length):
    ActualOldTopRouteTicket432:=
  (actualOldTopChainTickets432 (actualOldTopPhiLeafSwapChain432 q)).get i

variable {n:ℕ}[NeZero n]

def actualOldTopRemainderKeyValue432(row:ActualOrdinaryRowConstants)
    (U:Config n)(x:Site n)(J:HistTwo)(a:Fin 3):ActualOldTopRemainderKey432→ℝ
  | .cube q=>actualOldTopCubeConvolutionValue432 row U x J a q
  | .route q i=>actualOldTopPhiLeafRouteCorrection432 row U x J a q
      (actualOldTopRouteKeyTicket432 q i)

def actualOldTopRemainderKeyReads432(x:Site n):ActualOldTopRemainderKey432→Finset (Link n)
  | .cube q=>actualOldTopCubeConvolutionReads432 x q
  | .route q i=>actualOldTopPhiLeafRouteCorrectionReads432 x q
      (actualOldTopRouteKeyTicket432 q i)

/-- Conservative true length, includes all actual intermediate
route and cube/leaf reads. Original comparison/support reserve
may use larger complete hull including selector queries. -/
def actualOldTopRemainderKeyLength432:ActualOldTopRemainderKey432→ℕ
  | .cube q=>(actualOldTopCubeConvolutionRoute432 q).length+12
  | .route q i=>let ticket:=actualOldTopRouteKeyTicket432 q i
    ticket.p.length+ticket.q.length+4

/-- Actual unconverted kept residual labels. Ordered cross
and ordered square product preserve every original Krem
ticket; no numerical-sign grouping or assumed pair symmetry. -/
inductive ActualOldTopKeptResidualKey432
  | localQuartic
  | cross (q:ActualOldTopRemainderKey432)
  | square (q q':ActualOldTopRemainderKey432)

def actualOldTopPhysicalFaceGroup432(U:Config n)(x:Site n)(J:HistTwo):SU2:=
  actualOldCubePlaquetteGroup432 U x (orderedFaceAxis J 0) (orderedFaceAxis J 1)

/-- Literal per-ticket scalar value of primary (16.4).
Use actual SU2 chord quartic and actual iPauli curvature,
no Taylor or fictitious replacement field. No β multiplier. -/
def actualOldTopKeptResidualKeyValue432(row:ActualOrdinaryRowConstants)
    (U:Config n)(x:Site n)(J:HistTwo):ActualOldTopKeptResidualKey432→ℝ
  | .localQuartic=>(1-row.cdfine)*(chord (actualOldTopPhysicalFaceGroup432 U x J))^4/8
  | .cross q=>-Real.sqrt (1-row.cdfine)*
    ∑a:Fin 3,curvature (actualOldTopPhysicalFaceGroup432 U x J) a*
      actualOldTopRemainderKeyValue432 row U x J a q
  | .square q q'=>-(∑a:Fin 3,
      actualOldTopRemainderKeyValue432 row U x J a q*
      actualOldTopRemainderKeyValue432 row U x J a q')/2

def actualOldTopDirectFaceReads432(x:Site n)(J:HistTwo):Finset (Link n):=
  let i:=orderedFaceAxis J 0
  let j:=orderedFaceAxis J 1
  {(x,i),(advance x i,j),(advance x j,i),(x,j)}

def actualOldTopKeptResidualKeyReads432(x:Site n)(J:HistTwo):
    ActualOldTopKeptResidualKey432→Finset (Link n)
  | .localQuartic=>actualOldTopDirectFaceReads432 x J
  | .cross q=>actualOldTopDirectFaceReads432 x J∪actualOldTopRemainderKeyReads432 x q
  | .square q q'=>actualOldTopRemainderKeyReads432 x q∪actualOldTopRemainderKeyReads432 x q'

def actualOldTopKeptResidualKeyLength432:ActualOldTopKeptResidualKey432→ℕ
  | .localQuartic=>4
  | .cross q=>4+actualOldTopRemainderKeyLength432 q
  | .square q q'=>actualOldTopRemainderKeyLength432 q+actualOldTopRemainderKeyLength432 q'

/-- Every genuine unconverted numeric ticket depends only on
its physical stored source-link reads. The complete row
selector/owner queries still need the original explicit
guard support union, not removed by this theorem. -/
theorem actualOldTopRemainderKeyReadEq432(row:ActualOrdinaryRowConstants)
    (U V:Config n)(x:Site n)(J:HistTwo)(a:Fin 3)(q:ActualOldTopRemainderKey432)
    (h:∀e∈actualOldTopRemainderKeyReads432 x q,U e=V e):
    actualOldTopRemainderKeyValue432 row U x J a q=
      actualOldTopRemainderKeyValue432 row V x J a q:=by
  cases q with
  | cube b=>exact actualOldTopCubeConvolutionReadEq432 row U V x J a b h
  | route b i=>exact actualOldTopPhiLeafRouteCorrectionReadEq432 row U V x J a b
      (actualOldTopRouteKeyTicket432 b i) h

theorem actualOldTopDirectFaceReadEq432(U V:Config n)(x:Site n)(J:HistTwo)
    (h:∀e∈actualOldTopDirectFaceReads432 x J,U e=V e):
    actualOldTopPhysicalFaceGroup432 U x J=actualOldTopPhysicalFaceGroup432 V x J:=by
  have h0:=h (x,orderedFaceAxis J 0) (by simp [actualOldTopDirectFaceReads432])
  have h1:=h (advance x (orderedFaceAxis J 0),orderedFaceAxis J 1)
    (by simp [actualOldTopDirectFaceReads432])
  have h2:=h (advance x (orderedFaceAxis J 1),orderedFaceAxis J 0)
    (by simp [actualOldTopDirectFaceReads432])
  have h3:=h (x,orderedFaceAxis J 1) (by simp [actualOldTopDirectFaceReads432])
  simp [actualOldTopPhysicalFaceGroup432,actualOldCubePlaquetteGroup432,h0,h1,h2,h3]

theorem actualOldTopKeptResidualKeyReadEq432(row:ActualOrdinaryRowConstants)
    (U V:Config n)(x:Site n)(J:HistTwo)(q:ActualOldTopKeptResidualKey432)
    (h:∀e∈actualOldTopKeptResidualKeyReads432 x J q,U e=V e):
    actualOldTopKeptResidualKeyValue432 row U x J q=
      actualOldTopKeptResidualKeyValue432 row V x J q:=by
  cases q with
  | localQuartic=>
    have he:=actualOldTopDirectFaceReadEq432 U V x J h
    simp [actualOldTopKeptResidualKeyValue432,he]
  | cross q=>
    have hd:=actualOldTopDirectFaceReadEq432 U V x J
      (fun e he=>h e (Finset.mem_union_left _ he))
    have hk(a:Fin 3):actualOldTopRemainderKeyValue432 row U x J a q=
        actualOldTopRemainderKeyValue432 row V x J a q:=
      actualOldTopRemainderKeyReadEq432 row U V x J a q
        (fun e he=>h e (Finset.mem_union_right _ he))
    simp only [actualOldTopKeptResidualKeyValue432,hd,hk]
  | square q q'=>
    have hk(a:Fin 3):actualOldTopRemainderKeyValue432 row U x J a q=
        actualOldTopRemainderKeyValue432 row V x J a q:=
      actualOldTopRemainderKeyReadEq432 row U V x J a q
        (fun e he=>h e (Finset.mem_union_left _ he))
    have hk'(a:Fin 3):actualOldTopRemainderKeyValue432 row U x J a q'=
        actualOldTopRemainderKeyValue432 row V x J a q':=
      actualOldTopRemainderKeyReadEq432 row U V x J a q'
        (fun e he=>h e (Finset.mem_union_right _ he))
    simp only [actualOldTopKeptResidualKeyValue432,hk,hk']

/-- True positive-log value before mask splitting on the
actual signed raw channel and numerical row. This supplies
the existing original actual row occurrence (same β/z);
the 1/384 channel is applied once. -/
def actualOldTopKeptResidualPositiveLog432(row:ActualOrdinaryRowConstants)
    (z:ℂ)(U:Config n)(x:Site n)(J:HistTwo)(q:ActualOldTopKeptResidualKey432):ℂ:=
  -z*(1/384:ℂ)*(actualOldTopKeptResidualKeyValue432 row U x J q:ℂ)

section PhysicalMask
open Step17Source.Occupied.Reindex
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

/-- True physical original stored link union. Numerical key
reads on channel native coordinates plus EVERY actual
row selector candidate query, then actual signed stored map.
No output-only extra halo substitutes for numerical reads. -/
def actualOldTopKeptLabelPhysicalReads432
    (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)
    (t rsel:ℝ)(p:ActualOrdinarySclFace432 N)(q:ActualOldTopKeptResidualKey432):
    Finset (Link N.val):=
  let x:=(siteEquiv N cut).symm p.1
  let selector:Finset (Link N.val):=
    (actualOrdinarySclSelectorReads432 t rsel p).image
      (fun e=>((siteEquiv N cut).symm e.1,e.2))
  (selector∪actualOldTopKeptResidualKeyReads432 x p.2 q).image
    (actualOldOrdinarySignedNativeStored432 cut h)

/-- Complete actual physical site support contains the endpoint
vertices of all true stored input reads. Additional support
is the genuine original label comparison/halo/region metadata,
not deletion of any read. -/
def actualOldTopKeptLabelPhysicalSupport432
    (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)
    (t rsel:ℝ)(p:ActualOrdinarySclFace432 N)(q:ActualOldTopKeptResidualKey432)
    (extra:Finset (Site N.val)):Finset (Site N.val):=
  (actualOldTopKeptLabelPhysicalReads432 cut h t rsel p q).biUnion
      (fun e=>{e.1,advance e.1 e.2})∪extra

def actualOldTopKeptLabelGood432
    (cut:Paper.Lattice N)(U:Config N.val)(h:ActualFirstSignedChannel432)
    (t rsel:ℝ)(p:ActualOrdinarySclFace432 N)(q:ActualOldTopKeptResidualKey432)
    (extra:Finset (Site N.val)):Prop:=
  Disjoint (actualOldStartupFlags432 t U)
    (actualOldTopKeptLabelPhysicalSupport432 cut h t rsel p q extra)

def actualOldTopKeptLabelPhysicalLog432
    (row:ActualOrdinaryRowConstants)(z:ℂ)(cut:Paper.Lattice N)
    (U:Config N.val)(h:ActualFirstSignedChannel432)(p:ActualOrdinarySclFace432 N)
    (q:ActualOldTopKeptResidualKey432):ℂ:=
  actualOldTopKeptResidualPositiveLog432 row z
    (actualOldOrdinarySignedNativeField432 N cut U h)
    ((siteEquiv N cut).symm p.1) p.2 q

/-- Actual row selector good implication, using the TRUE
signed physical failed-face decoder and actual corner
support of every original query. The latter follows from
the complete stored four-link face pullback, including
negative predecessors. Never assumes all numerical paths
are good to conclude a Boolean branch. -/
theorem actualOldTopKeptLabelGoodImpliesSelector432
    (cut:Paper.Lattice N)(U:Config N.val)(h:ActualFirstSignedChannel432)
    (t rsel:ℝ)(halo:ℕ)(P:ActualOldTopCompulsoryOwnerReceipt432 cut U t rsel halo)
    (p:ActualOrdinarySclFace432 N)(q:ActualOldTopKeptResidualKey432)
    (extra:Finset (Site N.val))
    (hCorners:∀w∈actualOrdinarySclSelectorQueries432 t rsel p,
      actualOldPlaquetteCorners432 (actualOldTopPhysicalFace432 cut h w)⊆
        actualOldTopKeptLabelPhysicalSupport432 cut h t rsel p q extra)
    (hg:actualOldTopKeptLabelGood432 cut U h t rsel p q extra):
    actualOrdinarySclSelector432 (actualOldTopRawChannelField432 cut U h) t rsel p=true:=by
  cases hm:actualOrdinarySclSelector432 (actualOldTopRawChannelField432 cut U h) t rsel p
  · exfalso
    obtain ⟨w,hw⟩:=actualOldTopFailedQueriesNonempty432 cut U h t rsel p hm
    have hf:=P.mappedFailed h p w hw
    have hc:(actualOldTopPhysicalFace432 cut h w).1∈
        actualOldPlaquetteCorners432 (actualOldTopPhysicalFace432 cut h w):=by
      simp [actualOldPlaquetteCorners432]
    have hflag:(actualOldTopPhysicalFace432 cut h w).1∈actualOldStartupFlags432 t U:=
      Finset.mem_biUnion.mpr ⟨_,hf,hc⟩
    have hs:(actualOldTopPhysicalFace432 cut h w).1∈
        actualOldTopKeptLabelPhysicalSupport432 cut h t rsel p q extra:=
      hCorners w (Finset.mem_filter.mp hw).1 hc
    exact (Finset.disjoint_left.mp hg) hflag hs
  · rfl

/-- Original kept-row term on its original mp test. -/
def actualOldTopKeptLabelMaskedLog432
    (row:ActualOrdinaryRowConstants)(z:ℂ)(cut:Paper.Lattice N)
    (U:Config N.val)(h:ActualFirstSignedChannel432)(t rsel:ℝ)
    (p:ActualOrdinarySclFace432 N)(q:ActualOldTopKeptResidualKey432):ℂ:=
  if actualOrdinarySclSelector432 (actualOldTopRawChannelField432 cut U h) t rsel p
  then actualOldTopKeptLabelPhysicalLog432 row z cut U h p q else 0

/-- Exact original regular protected piece on genuine full
label good support. Long labels use it directly, short labels
go to actual original null conversion instead. -/
def actualOldTopKeptLabelGoodLog432
    (row:ActualOrdinaryRowConstants)(z:ℂ)(cut:Paper.Lattice N)
    (U:Config N.val)(h:ActualFirstSignedChannel432)(t rsel:ℝ)
    (p:ActualOrdinarySclFace432 N)(q:ActualOldTopKeptResidualKey432)
    (extra:Finset (Site N.val)):ℂ:=by
  classical
  exact if actualOldTopKeptLabelGood432 cut U h t rsel p q extra
    then actualOldTopKeptLabelPhysicalLog432 row z cut U h p q else 0

/-- Exact remaining original mp−G_X signed log. Nonzero
only when the actual kept row passes and the true complete
label hits a physical flag. Do not divide by any K. -/
def actualOldTopKeptLabelAttachmentLog432
    (row:ActualOrdinaryRowConstants)(z:ℂ)(cut:Paper.Lattice N)
    (U:Config N.val)(h:ActualFirstSignedChannel432)(t rsel:ℝ)
    (p:ActualOrdinarySclFace432 N)(q:ActualOldTopKeptResidualKey432)
    (extra:Finset (Site N.val)):ℂ:=by
  classical
  exact if actualOrdinarySclSelector432 (actualOldTopRawChannelField432 cut U h) t rsel p then
    if actualOldTopKeptLabelGood432 cut U h t rsel p q extra then 0
    else actualOldTopKeptLabelPhysicalLog432 row z cut U h p q
  else 0

theorem actualOldTopKeptLabelMaskSplit432
    (row:ActualOrdinaryRowConstants)(z:ℂ)(cut:Paper.Lattice N)
    (U:Config N.val)(h:ActualFirstSignedChannel432)(t rsel:ℝ)
    (p:ActualOrdinarySclFace432 N)(q:ActualOldTopKeptResidualKey432)
    (extra:Finset (Site N.val))
    (hg:actualOldTopKeptLabelGood432 cut U h t rsel p q extra→
      actualOrdinarySclSelector432 (actualOldTopRawChannelField432 cut U h) t rsel p=true):
    actualOldTopKeptLabelMaskedLog432 row z cut U h t rsel p q=
      actualOldTopKeptLabelGoodLog432 row z cut U h t rsel p q extra+
        actualOldTopKeptLabelAttachmentLog432 row z cut U h t rsel p q extra:=by
  classical
  by_cases hgood:actualOldTopKeptLabelGood432 cut U h t rsel p q extra
  · simp [actualOldTopKeptLabelMaskedLog432,actualOldTopKeptLabelGoodLog432,
      actualOldTopKeptLabelAttachmentLog432,hgood,hg hgood]
  · cases hp:actualOrdinarySclSelector432 (actualOldTopRawChannelField432 cut U h) t rsel p <;>
      simp [actualOldTopKeptLabelMaskedLog432,actualOldTopKeptLabelGoodLog432,
        actualOldTopKeptLabelAttachmentLog432,hgood,hp]

theorem actualOldTopKeptLabelAttachmentFlag432
    (row:ActualOrdinaryRowConstants)(z:ℂ)(cut:Paper.Lattice N)
    (U:Config N.val)(h:ActualFirstSignedChannel432)(t rsel:ℝ)
    (p:ActualOrdinarySclFace432 N)(q:ActualOldTopKeptResidualKey432)
    (extra:Finset (Site N.val))
    (hn:actualOldTopKeptLabelAttachmentLog432 row z cut U h t rsel p q extra≠0):
    ∃x∈actualOldStartupFlags432 t U,
      x∈actualOldTopKeptLabelPhysicalSupport432 cut h t rsel p q extra:=by
  classical
  have hg:¬actualOldTopKeptLabelGood432 cut U h t rsel p q extra:=by
    intro hgood
    apply hn
    cases hp:actualOrdinarySclSelector432 (actualOldTopRawChannelField432 cut U h) t rsel p <;>
      simp [actualOldTopKeptLabelAttachmentLog432,hgood,hp]
  exact Finset.not_disjoint_iff.mp hg

/-- Direct original long regular and attached source on the
actual chosen true-length cut. Short terms are not output as
regular before the actual signed curvature conversion. -/
def actualOldTopLongRegularLog432
    (row:ActualOrdinaryRowConstants)(z:ℂ)(cut:Paper.Lattice N)
    (U:Config N.val)(h:ActualFirstSignedChannel432)(t rsel:ℝ)
    (p:ActualOrdinarySclFace432 N)(q:ActualOldTopKeptResidualKey432)
    (extra:Finset (Site N.val))(rcut:ℕ):ℂ:=
  if rcut<actualOldTopKeptResidualKeyLength432 q then
    actualOldTopKeptLabelGoodLog432 row z cut U h t rsel p q extra else 0

def actualOldTopLongAttachmentLog432
    (row:ActualOrdinaryRowConstants)(z:ℂ)(cut:Paper.Lattice N)
    (U:Config N.val)(h:ActualFirstSignedChannel432)(t rsel:ℝ)
    (p:ActualOrdinarySclFace432 N)(q:ActualOldTopKeptResidualKey432)
    (extra:Finset (Site N.val))(rcut:ℕ):ℂ:=
  if rcut<actualOldTopKeptResidualKeyLength432 q then
    actualOldTopKeptLabelAttachmentLog432 row z cut U h t rsel p q extra else 0

/-- Original top negative-action prescribed C3/C4 are kept
in the canonical bulk. Their residual long copies have
positive-log +z times the original masked value, on that
same actual stored record/support, no fresh H averaging. -/
def actualOldTopLongC3NegativeCopyLog432
    (z:ℂ)(U:Paper.GaugeField N)(t:ℝ)
    (r:ActualOrdinaryClassicalC3Record N)(X:Finset (Paper.Lattice N))(rcut:ℕ):ℂ:=
  if rcut<∑ j:Fin 3,((r.route j).length+4) then
    z*(actualOrdinarySclC3Kept432 r U t X:ℂ) else 0

def actualOldTopLongC4NegativeCopyLog432
    (z:ℂ)(U:Paper.GaugeField N)(t:ℝ)
    (r:ActualOrdinaryClassicalC4Record N)(X:Finset (Paper.Lattice N))(rcut:ℕ):ℂ:=
  if rcut<∑ j:Fin 4,((r.route j).length+4) then
    z*(actualOrdinarySclC4Kept432 r U t X:ℂ) else 0

end PhysicalMask

end Step17Source.Occupied.Marked
