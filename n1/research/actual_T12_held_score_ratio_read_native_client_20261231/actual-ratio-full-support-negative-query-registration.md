# Actual first compound ratio full-support registration (literal finite ACsym−I; source-only)

31 Dec 10:47. Root T12 task. Exact pins #2476 merge 242293291c0ea776ffe91c13b3eab3609ccdd84a: ActualCompoundSelectedRowsWindows432 (3bf7a3e9...), OriginalActualSelectedGramWindowBinding851 (fullSelectedGram/Source), OriginalActualPhysicalWindowResidual851 (73b298f7..., actualRtilde/Csym), OriginalActualSelectedWindowMean851 db50cc90... (actualFullMean=−Ṙᵀj), packet190 ActualSelectedRatioOccurrence432 c7aa91ca..., packet203 ActualPhysicalRowMatrixRegistration432 05e4e991..., packet196 OriginalActualPhysicalFlatSymbolEntry851 31a6a2e... and ActualPhysicalStationaryFrame432, packet199 ActualOrderedStationaryFrameTable432, packet194 ActualCompoundSelectedCurvatureJet432. Also #2485 hNoInner/seed support, #2487 actual projected route generator. Original primary pp127–128 (10.24),(10.25), pp137–142 §11.1, pp156–158 (12.9)–(12.13). This is explicit actual source construction, no native replay or second ratio bound.

## 1. Exact finite negative selector restriction

Merged OriginalActualPhysicalRowsBuild851.retained literally checks EVERY q of face bank: decide(∀q,r q≤t exp(d p q/rsel)). Cannot treat it as syntactically local. Actual compact SU2 chord r≤2 by physicalUnitNorm and chord_sq; with t,rsel>0, every q outside d(p,q)≤rsel log(2/t) automatically passes. Indeed d/rsel>log(2/t), exp monotone, t exp(log(2/t))=2≥chord. Thus actual finite read roster geometric filter at that radius, independent of numerical chord/transported ell coefficient. Both fine mask AND output maskc (used in carry) need this theorem. Fixed rsel, t small, radius O_L(log(1/t))≪b after delay. Positive and negative checks retained; no resampling. Native candidate in ActualFirstRatioPhysicalReadRoster432.lean:
~~~lean
import ActualSelectedRatioOccurrence432
import ActualCompoundSelectedCurvatureJet432
import ActualPhysicalRowMatrixRegistration432
import ActualOrderedStationaryFrameTable432
import ActualChronologicalProjectedSupport432
import ActualLemma11ReferenceComponentArrays432
import OriginalActualSelectedGramWindowBinding851
import OriginalActualPhysicalRowsBuild851

noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix

theorem actualCompactChord_le_two (U:SU2) : chord U≤2 :=by
  have hu:=physicalUnitNorm U
  have hs:=chord_sq U
  have hn:0≤chord U:=Real.sqrt_nonneg _
  have hb:-1≤(fundamental U 0 0).re:=by
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg (fundamental U 0 0).im,
      sq_nonneg (fundamental U 0 1).re,
      sq_nonneg (fundamental U 0 1).im]
  nlinarith [hs,hb,hn]

def actualRetainedQuery {X:Type*}[Fintype X][DecidableEq X]
    (t rsel:ℝ)(d:X→X→ℝ)(p:X):Finset X:=by
  classical exact Finset.univ.filter fun q=>d p q≤rsel*Real.log(2/t)

theorem actualRetainedOutside {X:Type*}[Fintype X][DecidableEq X]
    (t rsel:ℝ)(ht:0<t)(hr:0<rsel)(d:X→X→ℝ)(p q:X)
    (hq:q∉actualRetainedQuery t rsel d p)(U:X→SU2):
    chord (U q)≤t*Real.exp(d p q/rsel):=by
  classical
  have hd:rsel*Real.log(2/t)<d p q:=by
    simpa only [actualRetainedQuery,Finset.mem_filter,Finset.mem_univ,true_and,
      not_le] using hq
  have hl:Real.log(2/t)<d p q/rsel:=by
    apply (lt_div_iff₀ hr).2
    simpa [mul_comm] using hd
  have he:2/t≤Real.exp(d p q/rsel):=by
    rw [←Real.exp_log (div_pos (by norm_num) ht)]
    exact Real.exp_le_exp.mpr hl.le
  calc
    chord (U q)≤2:=actualCompactChord_le_two _
    _=t*(2/t):=by field_simp
    _≤_:=mul_le_mul_of_nonneg_left he ht.le

theorem actualRetainedLocal {X:Type*}[Fintype X][DecidableEq X]
    (t rsel:ℝ)(ht:0<t)(hr:0<rsel)(d:X→X→ℝ)(p:X)(U V:X→SU2)
    (h:∀q∈actualRetainedQuery t rsel d p,U q=V q):
    retained t rsel d (fun q=>chord(U q)) p=
      retained t rsel d (fun q=>chord(V q)) p:=by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [retained_iff,retained_iff]
  constructor
  · intro hu q
    by_cases hq:q∈actualRetainedQuery t rsel d p
    · rw [←h q hq]; exact hu q
    · exact actualRetainedOutside t rsel ht hr d p q hq V
  · intro hv q
    by_cases hq:q∈actualRetainedQuery t rsel d p
    · rw [h q hq]; exact hv q
    · exact actualRetainedOutside t rsel ht hr d p q hq U
~~~
Source-only tactic precision if nlinarith direct proof requires explicit sq monotonicity from |Re|≤1; Bool.eq_iff_iff can instead cases booleans and simp. This is concrete actual finite selector, not new proxy.

## 2. Literal physical derivative potential versus full affine value support

Actual first F=RegisteredFace (N*2).val, B=RegisteredBond M.val, H true signed channels, AffineSlot=H×InputRow F B (two fine components/colors, one noise/color). Parent mask selected iff any active non-tree fine edge in WHOLE original derivative potential, copied to both components/colors. Positive reference:
* Fine direct p: actual signed [+μ,+ν,−μ,−ν] at fx(p), stored predecessor for inverse; existing actualNativeCurvatureJetOutside proves exact derivative zero outside.
* Secondary ell: for each u with a true lifted z∈[-R,R]^4, canonicalRoute z length≤R, endSigned fx(p) path=fx(u), include ALL u four-link derivative support; also direct p. RegisteredFirstInput ell is exactly actualCanonicalGaugeCoefficient with same actual Fourier symbol/path filter. No such lift ⇒ ell zero; outside union all dF terms zero ⇒ rawAffineCoeff zero. Transported ell path links themselves are copied/held VALUE reads, not automatically new active derivative arguments (affine derivative omits d ell). If original potential includes them conservatively, keep actual declared original selection, prove derivative subset rather than shrink mask.
* Noise b: actual finite selected Q_s predictor on hard MID, true 24-order preliminary and pair path guard, chosen analytical branch, connector/root average and every possible finite physical argument. Lift each actual stored MID link to firstLink and secondLink exactly. Existing actualAllOrderFrameGuardLocal and actualFrameOutsideInputLine/DerivativeOutside prove local objective and outside-input zero; IFT H^-1 gives zero dQ outside finite true frame+connector inputs. Original potential includes all possible physical argument paths, not current nonzero dQ. Orient channels by actual signed transformed path/common coordinate pullback, hard rotated parent with its actual cut; do not silently apply unrotated positive parity to changed channel.

Direct native positive-reference route source candidate:
~~~lean
variable {n:ℕ}[NeZero n]
def actualCanonicalLiftLabels (R:ℕ)(x y:Site n):Finset (Fin 4→Fin (2*R+1)):=by
  classical
  exact Finset.univ.filter fun u=>
    (canonicalRoute (boundedLiftVector R u)).length≤R ∧
      endSigned x (canonicalRoute (boundedLiftVector R u))=y

def actualCanonicalEntryLinkReads (R:ℕ)(x y:Site n):Finset (Link n):=
  (actualCanonicalLiftLabels R x y).biUnion fun u=>
    (actualRouteReads x (canonicalRoute (boundedLiftVector R u))).toFinset

theorem actualCanonicalEntryZeroOutside {A B:Type*}
    (F:FlatSymbol A B)(U:Config n)(R:ℕ)(x y:Site n)
    (a:A)(b:B)(ca cb:Fin 3)
    (h:actualCanonicalLiftLabels R x y=∅):
    actualCanonicalGaugeCoefficient F U R x y a b ca cb=0:=by
  classical
  unfold actualCanonicalGaugeCoefficient
  apply Finset.sum_eq_zero
  intro u hu
  have hn:u∉actualCanonicalLiftLabels R x y:=by rw [h]; simp
  have hn':¬ ((canonicalRoute (boundedLiftVector R u)).length≤R ∧
      endSigned x (canonicalRoute (boundedLiftVector R u))=y):=by
    simpa [actualCanonicalLiftLabels] using hn
  simp [hn']

theorem actualCanonicalEntryLocal {A B:Type*}
    (F:FlatSymbol A B)(U V:Config n)(R:ℕ)(x y:Site n)
    (a:A)(b:B)(ca cb:Fin 3)
    (h:∀l∈actualCanonicalEntryLinkReads R x y,U l=V l):
    actualCanonicalGaugeCoefficient F U R x y a b ca cb=
      actualCanonicalGaugeCoefficient F V R x y a b ca cb:=by
  classical
  unfold actualCanonicalGaugeCoefficient
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hp:(canonicalRoute (boundedLiftVector R u)).length≤R ∧
      endSigned x (canonicalRoute (boundedLiftVector R u))=y
  · have he:gaugeTransportEntry U x (canonicalRoute (boundedLiftVector R u)) ca cb=
        gaugeTransportEntry V x (canonicalRoute (boundedLiftVector R u)) ca cb:=
      gaugeTransportEntryActualReads U V x _ ca cb (fun l hl=>
        h l (Finset.mem_biUnion.mpr
          ⟨u,by simp [actualCanonicalLiftLabels,hp],by exact List.mem_toFinset.mpr hl⟩))
    simp [hp,he]
  · simp [hp]

variable (N M:ℕ+)
open Step17Source.Occupied.Reindex
def actualRegisteredFineFaceLinks (cutFine:Paper.Lattice (N*2))
    (p:RegisteredFace (N*2).val):Finset (FineLink N):=
  ((routeStoredLinks p.1
    (nativeSelectedFaceRoute (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))).map
      (fun l=>(siteEquiv (N*2) cutFine l.1,l.2))).toFinset

def actualRegisteredFineParentPotential (cutFine:Paper.Lattice (N*2))
    (R:ℕ)(p:RegisteredFace (N*2).val):Finset (FineLink N):=
  actualRegisteredFineFaceLinks N cutFine p ∪
    (Finset.univ.filter (fun u:RegisteredFace (N*2).val=>
      (actualCanonicalLiftLabels R p.1 u.1).Nonempty)).biUnion
        (actualRegisteredFineFaceLinks N cutFine)

def actualLiftMIDReadLinks (N:ℕ+)(cutN:Paper.Lattice N)
    (mid:Finset (Link N.val)):Finset (FineLink N):=
  mid.biUnion fun l=>
    let e:CoarseLink N:=(siteEquiv N cutN l.1,l.2)
    {firstLink N e,secondLink N e}
~~~
True finite frame/bond potential attaches actualFrameAllOrderTestReads on each endpoint patch and connector reads BEFORE lifting; complete Q value/derivative support still requires actual finite stationary frame/connector registration because current registeredFirstInput takes Q as argument. This is precise missing native finite IFT binding, not arbitrary matrix. For orientation channel use the actual transformed route parity and complete potential, above is positive-reference numeric locality lemma.

FULL affine f and L value reads: rawAffineCoeff includes copied Ubar dF/dQ, true ell transported path bank at its registered input, complete selector/frame/chart tests. rawAffineOffset sqrt w(D.fine or D.noise − pull D a). D.fine actual face or ell×faceK; D.noise actual W_b Q_b^-1. pull D sum over actual q with ANY permitted lifted M_f or M_n path. M_f mixed displacement 2(Lz−r)−ε true fine parity/cut; M_n output canonical length R/(2L); actual carry q uses own chord clamp or secondary retained mask (finite query §1) and ellc route and curvature faces. Include every actual true path/test and coarse read even if M value zero. N_h not required for this affine offset (other physical energy row, not pull). Fold frozen contribution ∑ over true potential edges raw L(a,q) frozen(q), with every edge actual tree/frozen mask, held log, copied base and full chart reads. Never truncate row f to a Gaussian patch. Raw U energy and copied affine rows distinct. 
~~~     
end Step17Source.Occupied.HardTwo
~~~


## 3. Exact seed-presence negative query and owner witness across changing seed universes

For actual chosen raw seed Sf/Sn/Bad at first step, each true raw seed key s has physical projected incident output site set sites(s). Define seedPresent(y)=∃s,y∈sites(s). For physical fine edge e project both endpoints through actual hard midpoint then ordinary centered parent. Define seedQuery(e)={y | dist(p0,y)≤10r OR dist(p1,y)≤10r}. Literal actualCompoundFrozenLink = (tree e=false) AND (∃y∈seedQuery(e),seedPresent(y)). This is exact INCLUDING negative answers; actualCompoundActiveLink and whole parent selectedRow local in tree and seed presence on every original potential edge, not just one success. Across different global chosen seed subtype universes use equality of seedPresent on these query sites, not equality of subtype IDs. 
~~~lean
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

def actualRatioSeedQuery (r:ℝ)(e:FineLink N):Finset (NativeSite M.val):=by
  classical
  exact Finset.univ.filter fun y=>
    dist (compoundNativeParent N M L cutN e.1) y≤10*r ∨
    dist (compoundNativeParent N M L cutN (e.1+Paper.unitStep e.2)) y≤10*r

def actualRatioSeedPresent {S:Type*}(sites:S→Finset (NativeSite M.val))
    (y:NativeSite M.val):Prop:=∃s:S,y∈sites s

theorem actualFrozenByLocalPresence {S:Type*}[Fintype S]
    (sites:S→Finset (NativeSite M.val))(r:ℝ)(tree:FineLink N→Bool)(e:FineLink N):
    actualCompoundFrozenLink N M L sites cutN r tree e=true ↔
      tree e=false ∧ ∃y∈actualRatioSeedQuery N M L cutN r e,
        actualRatioSeedPresent M sites y:=by
  classical
  simp only [actualCompoundFrozenLink,decide_eq_true_eq,actualRatioSeedQuery,
    Finset.mem_filter,Finset.mem_univ,true_and,actualRatioSeedPresent]
  constructor
  · rintro ⟨ht,s,y,hy,hd⟩
    exact ⟨ht,y,hd,⟨s,hy⟩⟩
  · rintro ⟨ht,y,hd,s,hy⟩
    exact ⟨ht,s,y,hy,hd⟩

theorem actualFrozenCompletionLocal {S T:Type*}[Fintype S][Fintype T]
    (sites:S→Finset (NativeSite M.val))(sites':T→Finset (NativeSite M.val))
    (r:ℝ)(tree tree':FineLink N→Bool)(e:FineLink N)
    (ht:tree e=tree' e)
    (h:∀y∈actualRatioSeedQuery N M L cutN r e,
      actualRatioSeedPresent M sites y↔actualRatioSeedPresent M sites' y):
    actualCompoundFrozenLink N M L sites cutN r tree e=
      actualCompoundFrozenLink N M L sites' cutN r tree' e:=by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [actualFrozenByLocalPresence,actualFrozenByLocalPresence,ht]
  constructor
  · rintro ⟨ht',y,hy,hs⟩
    exact ⟨ht',y,hy,(h y hy).mp hs⟩
  · rintro ⟨ht',y,hy,hs⟩
    exact ⟨ht',y,hy,(h y hy).mpr hs⟩
end Step17Source.Occupied.HardTwo
~~~
Every genuine raw seed present at queried y belongs exactly one actual mandatory raw-member B owner (ActualLemma11StableRawSeedOwner432), whose true H500 support contains its seed site at distance0. Ratio occurrence declared complete output support contains every seedQuery y of every read potential edge, including negative. Hence if present, joins B by actualProjectedSharedRead_join witness y. If absent no owner/seed vertex, no new label/multiplicity. Same seed seen by multiple windows and ratio factors still one B/seed reserve. Several distinct raw seed keys at one y remain distinct counts. DΓ output flags record actual B output seed fields only, not every query. Fine/noise seed with DΓ empty remains regular seeded rare grade. Original fine K incidence stays physical fine, not projected surrogate.

## 4. Literal finite ACsym−I support recursion (the actual selected coefficient, not a generic matrix)

Set G=FineCol N with inactive identity completion, typed R=AffineSlot for actual registered F/B/H. Let P(a) ⊂G be all colors of every ORIGINAL potential fine edge of that parent from §2. Actual parent selection and dF/dQ imply hL: q∉P(a)⇒rows.L a q=0 (structural for every physical argument). Define actual w=compoundWindows, rows=compoundSelectedRows, O=compoundFullWindowRoster radius; A=fullSelectedGram w rows, j=fullSelectedSource w rows; Rtilde=actualRtilde A O 0; Csym=actualSymCovariance A O; E=A Csym−I. CompleteRow(a) includes literal path, value/offset, frame, selector, activation, frozen, tag and negative query reads of §1–3. Declare its complete potential support before selected-gas graph. The finite dependencies:

1. Gram possible Adj(x,y)= (x=y OR ∃a:x,y∈P(a)). False ⇒ A_xy=0 structurally, both completions. True A_xy reads active bits x,y and all rows in true potential intersection (not current nonzero L). Complete row stencil included; original all-potential support may conservatively include full offset reads too. j_x reads active x and every row with x∈P(a), FULL f of each, including crossing-row held frozen outside window.
2. Rtilde(x,y) uses actual O.patch y (midpoint distance). Outside patch structurally zero; inside entire principal A on patch. Column read union all patch coordinates and all potential rows touching ANY patch coordinate, full active/tree/negative reads, crossing stencils; keep inactive identity rows. Csym(x,y) union the two possible column reads, only when x∈Patch y or y∈Patch x; both endpoints retained. This is actual Rtilde finite column source, not whole A^-1.
3. E_xy literal sum over z with Adj(x,z) and (z∈Patch y OR y∈Patch z) of A_xz Csym_zy minus δxy. Every omitted term structurally zero; keep all such candidate z and their Gram/window reads, even current value zero or derivative-only. Exact E coefficient may be zero but derivative nonzero. The identity E=½(D+A Dᵀ A^-1) is BOUND ONLY: never a full inverse numerical dependency.
4. Mean ā_z=−Σ_{v∈Patch z} Rtilde(v,z) j_v. Read column and source j_v for every patch v, all full offset reads. Linear residual (Aā+j)_x reads j_x plus Gram(x,z) and mean z supports for every possible Adj(x,z). This exactly binds ratioCoefficient linear.
5. Quadratic ordered RatioLabel(i,j,first,rest): actual x=loc i, first, rest..., y=loc j, each consecutive E entry plus terminal A entry. E internal sums are one numerical entry with full read bank, NOT independently selected ratio Mayer labels (that would change exp φ−1 factor table and overlap). Retain repeated chain indices, one actual ordered ratio label chosen at most once. Endpoint list [i,j] are ONLY Gaussian Z reads for exponent; intermediate coordinates and patch/row/source reads are HELD coefficient dependencies, not extra dimensions. Linear similarly one endpoint. Distinct selected occurrence sharing endpoint joined by actual physical site; covariance uses principal used endpoint union plus actual other zreads, no principal precision, no new law.

Native finite structural restriction and local equality leaf. This is tied to actual merged fullSelectedGram/Source/actualRtilde, uses P from actual parent derivative potential (proved by concrete path IFT registration above). It is not a new abstract inverse or ratio bound:
~~~lean
namespace Step17Source.Occupied.HardTwo.RatioRead
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
open Step17Source.Occupied.Marked
variable {G R I : Type*} [Fintype G][DecidableEq G][Fintype R]
variable (P : R→Finset G)

def gramPossible (x y:G):Prop := x=y ∨ ∃a:R,x∈P a ∧ y∈P a

def gramRows (x y:G):Finset R:=by
  classical exact Finset.univ.filter fun a=>x∈P a ∧ y∈P a

def sourceRows (x:G):Finset R:=by
  classical exact Finset.univ.filter fun a=>x∈P a

def gramNeighbors (x:G):Finset G:=by
  classical exact Finset.univ.filter fun y=>gramPossible P x y

def covPossible (O:NativeWindowRoster G)(x y:G):Prop:=
  x∈O.patch y ∨ y∈O.patch x

def errorSummation (O:NativeWindowRoster G)(x y:G):Finset G:=by
  classical exact (gramNeighbors P x).filter fun z=>covPossible O z y

theorem physicalFullGramOutside (w:Windows I G)(A:Rows G R)
    (hL:∀a q,q∉P a→A.L a q=0)(x y:G)(h:¬gramPossible P x y):
    fullSelectedGram w A x y=0:=by
  classical
  have hxy:x≠y:=fun e=>h (Or.inl e)
  unfold fullSelectedGram
  have hz:(∑a:R,w.coeff A a x*w.coeff A a y)=0:=by
    apply Finset.sum_eq_zero
    intro a _
    by_cases hx:x∈P a
    · have hy:y∉P a:=fun hy=>h (Or.inr ⟨a,hx,hy⟩)
      simp [Windows.coeff,hL a y hy]
    · simp [Windows.coeff,hL a x hx]
  rw [hz]
  simp [hxy]

theorem physicalCovOutside (A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (x y:G)(h:¬covPossible O x y):
    actualSymCovariance A O x y=0:=by
  have hx:x∉O.patch y:=fun hh=>h (Or.inl hh)
  have hy:y∉O.patch x:=fun hh=>h (Or.inr hh)
  simp [actualSymCovariance,actualRtilde,hx,hy]

theorem physicalGramLocal (w w':Windows I G)(A A':Rows G R)
    (hL:∀a q,q∉P a→A.L a q=0)(hL':∀a q,q∉P a→A'.L a q=0)
    (x y:G)(ha:x∈w.active↔x∈w'.active)(hb:y∈w.active↔y∈w'.active)
    (hr:∀a∈gramRows P x y,A.L a x=A'.L a x ∧ A.L a y=A'.L a y):
    fullSelectedGram w A x y=fullSelectedGram w' A' x y:=by
  classical
  unfold fullSelectedGram
  have hs:(∑a:R,w.coeff A a x*w.coeff A a y)=
      ∑a:R,w'.coeff A' a x*w'.coeff A' a y:=by
    apply Finset.sum_congr rfl
    intro a _
    by_cases hx:x∈P a
    · by_cases hy:y∈P a
      · obtain ⟨hl,hm⟩:=hr a (by simp [gramRows,hx,hy])
        simp [Windows.coeff,hl,hm,ha,hb]
      · simp [Windows.coeff,hL a y hy,hL' a y hy]
    · simp [Windows.coeff,hL a x hx,hL' a x hx]
  rw [hs]; simp [ha]

theorem physicalSourceLocal (w w':Windows I G)(A A':Rows G R)
    (hL:∀a q,q∉P a→A.L a q=0)(hL':∀a q,q∉P a→A'.L a q=0)
    (x:G)(ha:x∈w.active↔x∈w'.active)
    (hr:∀a∈sourceRows P x,A.L a x=A'.L a x ∧ A.f a=A'.f a):
    fullSelectedSource w A x=fullSelectedSource w' A' x:=by
  classical
  unfold fullSelectedSource
  apply Finset.sum_congr rfl
  intro a _
  by_cases hx:x∈P a
  · obtain ⟨hl,hf⟩:=hr a (by simp [sourceRows,hx])
    simp [Windows.coeff,hl,hf,ha]
  · simp [Windows.coeff,hL a x hx,hL' a x hx]

theorem physicalRtildeLocal (A B:Matrix G G ℝ)(O:NativeWindowRoster G)
    (x y:G)(h:∀i∈O.patch y,∀j∈O.patch y,A i j=B i j):
    actualRtilde A O 0 x y=actualRtilde B O 0 x y:=by
  have hg:actualLocalGram A O 0 y=actualLocalGram B O 0 y:=by
    ext i j
    simp [actualLocalGram,ActualPrincipalGramSpectral851.actualWindow,
      NativeWindowRoster.embed,h i.1 i.2 j.1 j.2]
  simp [actualRtilde,hg]

theorem physicalCovLocal (A B:Matrix G G ℝ)(O:NativeWindowRoster G)
    (x y:G)
    (hxy:x∈O.patch y→∀i∈O.patch y,∀j∈O.patch y,A i j=B i j)
    (hyx:y∈O.patch x→∀i∈O.patch x,∀j∈O.patch x,A i j=B i j):
    actualSymCovariance A O x y=actualSymCovariance B O x y:=by
  have h1:actualRtilde A O 0 x y=actualRtilde B O 0 x y:=by
    by_cases h:x∈O.patch y
    · exact physicalRtildeLocal A B O x y (hxy h)
    · simp [actualRtilde,h]
  have h2:actualRtilde A O 0 y x=actualRtilde B O 0 y x:=by
    by_cases h:y∈O.patch x
    · exact physicalRtildeLocal A B O y x (hyx h)
    · simp [actualRtilde,h]
  simp [actualSymCovariance,h1,h2]

theorem physicalErrorSum (w:Windows I G)(A:Rows G R)(O:NativeWindowRoster G)
    (hL:∀a q,q∉P a→A.L a q=0)(x y:G):
    (fullSelectedGram w A * actualSymCovariance (fullSelectedGram w A) O-1) x y=
      (∑z∈errorSummation P O x y,
        fullSelectedGram w A x z *
          actualSymCovariance (fullSelectedGram w A) O z y)-
        (if x=y then 1 else 0):=by
  classical
  simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.one_apply]
  congr 1
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ hn
  by_cases ha:gramPossible P x z
  · have hc:¬covPossible O z y:=fun hh=>hn (by simp [errorSummation,gramNeighbors,ha,hh])
    rw [physicalCovOutside _ _ _ _ hc,mul_zero]
  · rw [physicalFullGramOutside P w A hL x z ha,zero_mul]
end Step17Source.Occupied.HardTwo.RatioRead
~~~
Syntax source-only; actual namespace of actualWindow may need XuGap qualifier, Matrix.one_apply branch orientation, and Windows.coeff simp active membership. Continue exact E locality rewriting both charts to physicalErrorSum same candidate Finset and local Gram/Cov equality. Mean restrict patch by actualExteriorColumn, linear residual by gramNeighbors, ratio chain local equality by List recursion; endpoint Z equality then exact ratioExponent. All these are finite literal source operations, not independent truth of a larger inverse.


## 5. Distinct typed read, hard-protector argument, and used-coordinate rosters

Actual physical ratio source decoration must retain three DIFFERENT sets; this matters for author_t12's (12.6) score client.

* Physical coefficient dependency bank: separate rawFineLinks, copiedFineLinks, final W links, fixed held frozen links/logs, tree bits, actual output seedPresence query sites, actual finite reference keys tree/frame/connector (ActualReferenceTag), actual retained priority/selector/instruction/history read supports. Union fieldwise in the finite recursion of §4. These are the complete declared actual numerical/negative reads. They are projected to output solely for graph support via fineLinkSites/finePathSites and compoundNativeParent, output-only actual W endpoints, reference key anchors and seedQuery sites. Native ActualOutputDecoratedRead conversion: full physical path endpoint support in finePaths/base; windowReads includes all true full patch coordinate sites and crossing row reads; frozenReads only actual held-link read endpoints; output includes literal final W query roots and seedQuery sites, including negative queries. Actual complete support used for exact graph; a larger geometric envelope may be used ONLY in positive estimates (unless original source declared that full potential support).
* True remaining HARD ARGUMENT LINKS JΓ of (12.6): this is NOT the above coefficient halo, not numerical chain indices, not all frozenReads and not just ratioEndpoints. Each actual occurrence retaining a hard fine-variable protector uses its actual physical possible hard argument links (complete raw curvature/selector/repair/clipped comparison column/graph/trace or companion support from original chosen factor). For the ratio factor itself, ordinary fixed-chart A,j,E use copied/held row and actual seed/passive/frozen values; no additional active raw U hard argument should be invented from passive window/negative-test reads. If original actual ratio occurrence is accompanied by a hard protector, register its actual raw fine link potential of that *protector* separately; other ratio window/row dependencies are not automatically in JΓ. On each selected component take union of hardArgLinks over ALL actual occurrences, intersect actual active links, and hold all three true color coordinates of each such link once. Frozen raw links already held outer Haar; tree links fixed; do not include extra Z dimension. For a variable selected chart the hardArgLinks roster is fixed by retained branch/support, not numerical nonzero derivative. A factor with no hard fine argument may have nonempty halo and used Gaussian endpoints. Exact typed source extension:
~~~lean
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable {Seed:Type*}[Fintype Seed]

structure ActualRatioPhysicalReadRoster where
  rawFine : Finset (FineLink N)
  copiedFine : Finset (FineLink N)
  finalOutput : Finset (Paper.Lattice M × Fin 4)
  heldFrozen : Finset (FineLink N)
  treeTests : Finset (FineLink N)
  seedPresenceQueries : Finset (NativeSite M.val)
  refTags : Finset (ActualReferenceTag M)
  hardArgLinks : Finset (FineLink N)
  fullWindowCols : Finset (FineCol N)
  auxiliaryDeclaredFine : Finset (FSite N)
  auxiliaryDeclaredOut : Finset (NativeSite M.val)

def actualHardHeldActiveColors
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:FineLink N→Bool)
    (D:ActualRatioPhysicalReadRoster N M):
    Finset (ActiveCol N M L sites cutN r tree):=by
  classical exact Finset.univ.filter fun g=>g.val.1∈D.hardArgLinks

theorem actualHardHeldColorMem
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:FineLink N→Bool)
    (D:ActualRatioPhysicalReadRoster N M)
    (q:ActiveCol N M L sites cutN r tree):
    q∈actualHardHeldActiveColors N M L cutN sites r tree D ↔
      q.val.1∈D.hardArgLinks:=by
  classical simp [actualHardHeldActiveColors]

def actualRatioDeclaredFineSupport (D:ActualRatioPhysicalReadRoster N M):Finset (FSite N):=
  (D.rawFine∪D.copiedFine∪D.heldFrozen∪D.treeTests∪D.hardArgLinks).biUnion
    (fineLinkSites N) ∪
  D.fullWindowCols.biUnion (fun g=>fineLinkSites N g.1) ∪ D.auxiliaryDeclaredFine

def actualRatioDeclaredOutputSupport
    (cutOut:Paper.Lattice M)(D:ActualRatioPhysicalReadRoster N M):Finset (NativeSite M.val):=
  (actualRatioDeclaredFineSupport N M D).image (compoundNativeParent N M L cutN) ∪
    D.seedPresenceQueries ∪ D.auxiliaryDeclaredOut ∪
    (D.refTags.image fun k=>actualReferenceAnchor N M L cutN (.inr k)) ∪
    D.finalOutput.biUnion (fun e=>
      {toNativeSite ((siteEquiv M cutOut).symm e.1),
       toNativeSite ((siteEquiv M cutOut).symm (e.1+Paper.unitStep e.2))})

theorem actualRatioPositiveSeedSharedSite
    (cutOut:Paper.Lattice M)(D:ActualRatioPhysicalReadRoster N M)
    (y:NativeSite M.val)(h:y∈D.seedPresenceQueries):
    y∈actualRatioDeclaredOutputSupport N M L cutN cutOut D:=by
  simp [actualRatioDeclaredOutputSupport,h]
end Step17Source.Occupied.HardTwo
~~~
Potential names require opening Reindex and ActualGeneratedSeedGeometry851 for siteEquiv/toNativeSite; no compiler. This record is typed ledger of ACTUAL primitive sources in §§1–4, not freely chosen row values. Implement fieldwise finite union and actual ratio chain recursion using literal GramRows/patch/errorSummation. Exact graph factorization may use declared whole read including hard arguments; actual held JΓ separate typed union before (12.6) Jacobian. Author_t12 can use actualHardHeldActiveColors client after global selected component union of these hardArgLinks. Do not derive hard held argument roster merely from projected geometric support.

* Actual Gaussian used coordinates zread: ratio exponent is exactly the existing ratioEndpoints list converted to finite set (retain repeated endpoint multiplicity separately for d_gamma and 16rho). Union over actual selected occurrences AND other true raw Z reads, not over hardArgLinks or whole coefficient patch. If a hard-active argument belongs JΓ it is already a true actual raw Z read of its hard term on the original chart, and after change of variables its coordinate is held U, as original (12.6); preserve its role in actual used/held chart, not infer from structural support. The score receiver uses same used C submatrix and its held-coordinate transformation. A ratio intermediate index may be active in full A but is not integrated solely because used numerically as an E index. Every actual used endpoint's FULL original Patch belongs declared window read (physical endpoints, crossing rows and dependencies). Thus existing actualProjectedSelectedJoinedWindow/principal marginal and actual same reference factor theorem apply with explicit support. This resolves support vs dimension and hard argument vs halo. No fictitious independent coordinate or ratio-tag bank.

## 6. Exact local propagation beyond finite error restriction

If two actual completions agree on each CompleteRow(a) read, including local seed presence (not subtype identity), tree/frozen/chart data and actual geometric potential/patch and all physical raw/copied/W transport values, then rawAffineCoeff, rawAffineOffset and actual compoundSelectedRows entry/offset agree wherever the row read is requested. No global active set required. Use physicalGramLocal and physicalSourceLocal. For error E_xy use physicalErrorSum on each chart with identical structural candidate Finset; each surviving A_xz and Csym_zy agrees by requested local row/window data. For mean ā_x use actualFullMean = −Rtildeᵀ j and actualExteriorColumn to restrict to Patch x exactly; Rtilde and all local source coords agree by above. For linear residual restrict A-row sum to gramNeighbors (outside structurally zero) and add true j_x. For ordered chain, induct over remaining list: terminal A equality; cons E equality times inductive tail; thus actualRatioChain and ratioCoefficient match. At same β,g and actual endpoint z coordinates, ratioExponent and exp−1 match. This is the exact locality needed before integrated component factorization; no equality required between globally full A or E, no recomputation of C. Its proof is finite sum/submatrix/induction and uses already merged Matrix lemmas. Countable path shapes truncate only outer occurrence labels; underlying actual chart, full A,j,windows unchanged.

The original ratioFullReads function stores only numeric chain list; it must be ENRICHED by above complete coefficient source bank, not be mistaken for complete support. Likewise endpoint-only half-weight hit theorem is valid bound but not sufficient physical source support. Author_t12 actual weighted full-support ratio chain proof uses exactly the finite Adj/Csym candidate and complete crossing-row read halos here; original (10.25) joint endpoint overlap remains one per actual selected ratio label. The actual gauge primitive path/selector locality can be checked on finite lifted candidate sets from §2 and finite retained query §1. The outstanding native supplier is the actual all-orientation first predictor dQ full protected objective/connector and copied-chart exact selection registration, and complete actual rowReadAgree from those concrete source tables. No arbitrary numeric Q accepted in proof. The original first complete generator #2487 plus this explicit ratio support enrichment avoids false physical joins and missing negative tests. Native strict replay of new small leaves and all factor-table Hreg/Hseed/remeasure registration remain, no T score.


### Robust small native selector algebra replay suggestion

Replace §1 direct nlinarith endpoint proof with explicit square lemma already used in OriginalActualPhysicalRowsBuild851.curvatureAbs:
~~~lean
theorem actualCompactChord_le_two (U:SU2) : chord U≤2 :=by
  have hz:(fundamental U 0 0).re^2≤(1:ℝ)^2:=by
    nlinarith [physicalUnitNorm U,sq_nonneg (fundamental U 0 0).im,
      sq_nonneg (fundamental U 0 1).re,sq_nonneg (fundamental U 0 1).im]
  have ha:|(fundamental U 0 0).re|≤1:=abs_le_of_sq_le_sq hz (by norm_num)
  have hb:-1≤(fundamental U 0 0).re:=(abs_le.mp ha).1
  have hc:chord U^2≤(2:ℝ)^2:=by linarith [chord_sq U]
  have hh:|chord U|≤2:=abs_le_of_sq_le_sq hc (by norm_num)
  rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at hh
~~~
For proving Bool equality without relying on Bool.eq_iff_iff exact name, formulate locality as `(retained ... = true) ↔ (retained ...=true)`, prove by retained_iff and then cases the two Bool values simp at this iff. Similarly seed frozen locality. Both small leaves compile independently of actual heavy path frame chain once imported original physical row + seed geometry.
