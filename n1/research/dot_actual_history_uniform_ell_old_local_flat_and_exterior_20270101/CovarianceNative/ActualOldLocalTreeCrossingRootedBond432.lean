import ActualOldLocalTreeRootedGapCore432

/-! True old native centered forest crossing, using the ORIGINAL
rootedBond formula directly on its physical pair and connector
tables. Table-specific endpoint, normalization and read receipts
are retained. No unknown linear functional or hard-half model. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {S T J K P:Type}[Fintype S][Nonempty S][Fintype T][Nonempty T]
  [Fintype J][Fintype K][Fintype P]
theorem actualOldLocalTreeCrossingRootedBond432
    (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (e:Link N.val)(A:Cochain N.val)(φ:Site N.val→ℝ)(δ:ℝ)(hδ:0≤δ)
    (hTree:∀f,actualOldPhysicalForestMask432 L hL hNM tag f=true→A f=0)
    (site:S→Site N.val)(site':T→Site N.val)(path:S→S→J→List Step)(path':T→T→K→List Step)
    (w:J→ℝ)(w':K→ℝ)(hw:∀o,0≤w o)(hw':∀o,0≤w' o)
    (hwn:∑o,w o=1)(hwn':∑o,w' o=1)
    (he:∀x y o,endSigned (site x) (path x y o)=site y)
    (he':∀x y o,endSigned (site' x) (path' x y o)=site' y)
    (root:S)(root':T)(left:P→S)(right:P→T)(conn:P→List Step)(weight:P→ℝ)
    (hweight:∀i,0≤weight i)(hweightN:∑i,weight i=1)
    (hc:∀i,endSigned (site (left i)) (conn i)=site' (right i))
    (hroot:site root=actualOldNativeCenteredRoot432 L hL hNM e.1)
    (hroot':site' root'=actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))
    (KL KR KC:ℕ)
    (hlenL:∀x y o,(path x y o).length≤KL)(hlenR:∀x y o,(path' x y o).length≤KR)
    (hlenC:∀i,(conn i).length≤KC)
    (hreadL:∀x y o,∀f∈actualRouteReads (site x) (path x y o),|(A-gradient φ) f|≤δ)
    (hreadR:∀x y o,∀f∈actualRouteReads (site' x) (path' x y o),|(A-gradient φ) f|≤δ)
    (hreadC:∀i,∀f∈actualRouteReads (site (left i)) (conn i),|(A-gradient φ) f|≤δ)
    (hLocal:|(A-gradient φ) e|≤δ)
    (hLread:∀f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM e.1)
      (actualOldNativeTreeRoute432 L tag e.1),|(A-gradient φ) f|≤δ)
    (hRread:∀f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))
      (actualOldNativeTreeRoute432 L tag (advance e.1 e.2)),|(A-gradient φ) f|≤δ):
    |A e-rootedBond site site' path path' w w' root root' left right conn weight A|≤
      (1+2*(KL:ℝ)+2*(KR:ℝ)+KC+2*(4*(L-1):ℕ))*δ:=by
  let Q := rootedBond site site' path path' w w' root root' left right conn weight
  have hQ:=actualRootedBondReadBound432 site site' path path' w w' hw hw' hwn hwn'
    root root' left right conn weight hweight hweightN (A-gradient φ) KL KR KC δ hδ
    hlenL hlenR hlenC hreadL hreadR hreadC
  change |Q (A-gradient φ)|≤_ at hQ
  have hl:=actualOldTreeAxialEndpointBound432 L hL hNM tag A φ δ hδ hTree e.1 hLread
  have hr:=actualOldTreeAxialEndpointBound432 L hL hNM tag A φ δ hδ hTree (advance e.1 e.2) hRread
  have hg:=rootedBondGradient site site' path path' w w' hwn hwn' he he'
    root root' left right conn weight hweightN hc φ
  change Q (gradient φ)=φ (site' root')-φ (site root) at hg
  rw [hroot,hroot'] at hg
  have hs:=actualRootedBond_sub432 site site' path path' w w' root root' left right conn weight A (gradient φ)
  change Q (A-gradient φ)=Q A-Q (gradient φ) at hs
  rw [hg] at hs
  change |A e-Q A|≤_
  have hEq:A e-Q A=(A-gradient φ) e-Q (A-gradient φ)+
      (φ (advance e.1 e.2)-φ (actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2)))-
      (φ e.1-φ (actualOldNativeCenteredRoot432 L hL hNM e.1)):=by
    rw [hs]
    simp only [Pi.sub_apply,gradient]
    ring
  rw [hEq]
  have h1:= (abs_sub ((A-gradient φ) e) (Q (A-gradient φ))).trans (add_le_add hLocal hQ)
  have h2:= (abs_add_le ((A-gradient φ) e-Q (A-gradient φ))
    (φ (advance e.1 e.2)-φ (actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2)))).trans
    (add_le_add h1 hr)
  have h3:= (abs_sub ((A-gradient φ) e-Q (A-gradient φ)+
    (φ (advance e.1 e.2)-φ (actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))))
    (φ e.1-φ (actualOldNativeCenteredRoot432 L hL hNM e.1))).trans (add_le_add h2 hl)
  linarith
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldLocalTreeCrossingRootedBond432
