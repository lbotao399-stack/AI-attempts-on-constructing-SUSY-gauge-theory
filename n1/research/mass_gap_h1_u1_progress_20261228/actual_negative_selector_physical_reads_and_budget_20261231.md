# Actual selected fine/coarse query link roster and original selector budget

Root requested actual held support client, not radius arithmetic. The compiled Input evaluator selects exactly native group plaquette from the row's own raw or copied field; actual native group product has stored edges (x,μ),(advance x μ,ν),(advance x ν,μ),(x,ν), with inverses on last two. This candidate connects the radius iff to actual four read sites, and preserves original directed distance conventions.

## Native candidate ActualNegativeSelectorPhysicalReads432.lean

~~~lean
import ActualNegativeSelectorInput432

noncomputable section
namespace ActualNegativeSelectorPhysicalReads432
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalRowPriceBinding851
  ActualNegativeSelectorInput432

variable {n m : ℕ} [NeZero n] [NeZero m]
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
  [DecidableEq F] [DecidableEq C]

def faceReads {k : ℕ} [NeZero k] (x : Site k) (μ ν : Fin 4) :
    Finset (Link k) :=
  {(x,μ), (advance x μ,ν), (advance x ν,μ), (x,ν)}

theorem faceGroupLocal {k : ℕ} [NeZero k] (U V : Config k)
    (x : Site k) (μ ν : Fin 4)
    (h : ∀ e ∈ faceReads x μ ν, U e = V e) :
    plaquetteGroup U x μ ν = plaquetteGroup V x μ ν := by
  have h0 := h (x,μ) (by simp [faceReads])
  have h1 := h (advance x μ,ν) (by simp [faceReads])
  have h2 := h (advance x ν,μ) (by simp [faceReads])
  have h3 := h (x,ν) (by simp [faceReads])
  unfold plaquetteGroup
  rw [h0,h1,h2,h3]

def fineMaskReads
    (X : Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (p : F) : Finset (Link n) :=
  (ActualNegativeSelectorRadius432.query X.t X.rsel X.df p).biUnion
    (fun q => faceReads (X.fx q) (X.fμ q) (X.fν q))

def coarseMaskReads
    (X : Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (p : C) : Finset (Link m) :=
  (ActualNegativeSelectorRadius432.query X.tc X.rsel X.dc p).biUnion
    (fun q => faceReads (X.cx q) (X.cμ q) (X.cν q))

/-- Raw/copy field replacement in the very same literal physical mask.
Other row values and kernels are not used by this mask. -/
theorem fineMaskFieldLocal
    (X : Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (U' : Config n) (p : F) (ht : 0 < X.t) (hr : 0 < X.rsel)
    (h : ∀ e ∈ fineMaskReads X p, X.U e = U' e) :
    X.eval.mask p = ({X with U := U'}).eval.mask p := by
  classical
  let Y := {X with U := U'}
  have ha : ∀ q ∈ ActualNegativeSelectorRadius432.query X.t X.rsel X.df p,
      chord (X.fineGroup q) = chord (Y.fineGroup q) := by
    intro q hq
    apply congrArg chord
    change plaquetteGroup X.U (X.fx q) (X.fμ q) (X.fν q) =
      plaquetteGroup U' (X.fx q) (X.fμ q) (X.fν q)
    apply faceGroupLocal
    intro e he
    exact h e (Finset.mem_biUnion.mpr ⟨q,hq,he⟩)
  have he : (X.eval.mask p = true) ↔ (Y.eval.mask p = true) := by
    rw [actualInputFineMaskRadius X p ht hr,
      actualInputFineMaskRadius Y p ht hr]
    change (∀ q ∈ ActualNegativeSelectorRadius432.query X.t X.rsel X.df p,
      chord (X.fineGroup q) ≤ X.t * Real.exp (X.df p q / X.rsel)) ↔
      (∀ q ∈ ActualNegativeSelectorRadius432.query X.t X.rsel X.df p,
      chord (Y.fineGroup q) ≤ X.t * Real.exp (X.df p q / X.rsel))
    constructor
    · intro hq q hmem
      rw [← ha q hmem]
      exact hq q hmem
    · intro hq q hmem
      rw [ha q hmem]
      exact hq q hmem
  change X.eval.mask p = Y.eval.mask p
  cases hX : X.eval.mask p <;> cases hY : Y.eval.mask p <;> simp_all

theorem coarseMaskFieldLocal
    (X : Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (V' : Config m) (p : C) (ht : 0 < X.tc) (hr : 0 < X.rsel)
    (h : ∀ e ∈ coarseMaskReads X p, X.V e = V' e) :
    X.eval.maskc p = ({X with V := V'}).eval.maskc p := by
  classical
  let Y := {X with V := V'}
  have ha : ∀ q ∈ ActualNegativeSelectorRadius432.query X.tc X.rsel X.dc p,
      chord (X.coarseGroup q) = chord (Y.coarseGroup q) := by
    intro q hq
    apply congrArg chord
    change plaquetteGroup X.V (X.cx q) (X.cμ q) (X.cν q) =
      plaquetteGroup V' (X.cx q) (X.cμ q) (X.cν q)
    apply faceGroupLocal
    intro e he
    exact h e (Finset.mem_biUnion.mpr ⟨q,hq,he⟩)
  have he : (X.eval.maskc p = true) ↔ (Y.eval.maskc p = true) := by
    rw [actualInputCoarseMaskRadius X p ht hr,
      actualInputCoarseMaskRadius Y p ht hr]
    change (∀ q ∈ ActualNegativeSelectorRadius432.query X.tc X.rsel X.dc p,
      chord (X.coarseGroup q) ≤ X.tc * Real.exp (X.dc p q / X.rsel)) ↔
      (∀ q ∈ ActualNegativeSelectorRadius432.query X.tc X.rsel X.dc p,
      chord (Y.coarseGroup q) ≤ X.tc * Real.exp (X.dc p q / X.rsel))
    constructor
    · intro hq q hmem
      rw [← ha q hmem]
      exact hq q hmem
    · intro hq q hmem
      rw [ha q hmem]
      exact hq q hmem
  change X.eval.maskc p = Y.eval.maskc p
  cases hX : X.eval.maskc p <;> cases hY : Y.eval.maskc p <;> simp_all

end ActualNegativeSelectorPhysicalReads432
~~~

Aliased positive stored edges can coincide on very small lattice or degenerate orientation, finite set dedup is correct (all four arguments still in actual product). Both negative/success/fail outcomes covered: Bool equality, not one implication. Record update is just one convenient way to show exact field-read dependence; actual independent completions with same geometry, t, distance but other kernels all differing have the same criterion definitionally via earlier actualRetainedRadius. Specifically for copied rows X all M/N/ell values may differ at unrelated rows, mask depends on own U and V only. All old active/frozen and copied selection predicates remain unchanged. No full rowReadAgree inferred from just masks.

## True registered face budget, orientation and transpose distance

Existing compiled b1-native432/OriginalActualNativeFaceSelectorBall851.lean defines original nativeSupDist via Nat.find on integer lifts, exact faceDist anchor p q := nativeSupDist(anchor q)(anchor p). Actual registeredFaceDistance uses this argument order. Existing faceBallCard bounds the reverse query ball (p↦d p z), whereas actual mask uses q↦d z q; one must establish symmetry or explicitly invert each lift. Native small candidate below establishes symmetry for this exact distance using same witness of least radius, not invoking a separate metric.

~~~lean
import OriginalActualNativeFaceSelectorBall851
import ActualNegativeSelectorRadius432

noncomputable section
namespace ActualNegativeSelectorRegisteredBudget432
open XuGap.ActualNativeFaceSelectorBall851
variable {n : ℕ} [NeZero n]

theorem nativeSupDist_reverse_le (x y : Site n) :
    nativeSupDist y x ≤ nativeSupDist x y := by
  obtain ⟨r,he,hr⟩ := nativeSupSpec x y
  unfold nativeSupDist
  apply Nat.find_min'
  refine ⟨fun i => -r i, ?_, ?_⟩
  · funext i
    have hi := congrFun he i
    change x i + (r i : ZMod n) = y i at hi
    change y i + ((-r i : ℤ) : ZMod n) = x i
    rw [← hi, Int.cast_neg, add_neg_cancel_right]
  · intro i
    rw [abs_neg]
    exact hr i

theorem nativeSupDist_symm (x y : Site n) :
    nativeSupDist x y = nativeSupDist y x :=
  le_antisymm (nativeSupDist_reverse_le y x) (nativeSupDist_reverse_le x y)

variable {F : Type} [Fintype F] [DecidableEq F]

theorem registeredQuery_eq_ball (anchor : F → Site n) (p : F) (t r : ℝ) :
    ActualNegativeSelectorRadius432.query t r (faceDist anchor) p =
      XuGap.ActualFailedSelectorWitnessPrice851.ball (faceDist anchor) p
        (r * Real.log (2/t)) := by
  classical
  ext q
  rw [ActualNegativeSelectorRadius432.query_mem]
  simp only [XuGap.ActualFailedSelectorWitnessPrice851.ball,Finset.mem_filter,
    Finset.mem_univ,true_and,faceDist]
  rw [nativeSupDist_symm (anchor q) (anchor p)]

theorem registeredQueryCard (anchor : F → Site n) (orient : F → Fin 4 × Fin 4)
    (hinj : Function.Injective (fun p : F => (anchor p,orient p)))
    (p : F) (t r : ℝ) (hR : 0 ≤ r * Real.log (2/t)) :
    ((ActualNegativeSelectorRadius432.query t r (faceDist anchor) p).card : ℝ)
      ≤ 256 * (1 + r * Real.log (2/t)) ^ 4 := by
  rw [registeredQuery_eq_ball]
  exact faceBallCard anchor orient hinj p _ hR

end ActualNegativeSelectorRegisteredBudget432
~~~

In reverse lemma `unfold nativeSupDist` also unfolds RHS in goal; its hr still definally same radius. If simplifier sees theorem add_neg_cancel_right as nonexistent use `rw [←hi,Int.cast_neg]; abel`. Main registeredFaceDistance literal uses nativeSupDist(toNativeSite y.1)(toNativeSite x.1), exactly faceDist at actual anchor. Distinct face axes sorted pair injective because HistTwo is 2-element axis Finset and its ordered min/max determine it. Existing original faceBallCard accepts injectivity; actual RegisteredFace (site, HistTwo) proof by Finset ext or explicit Fin6 enumeration. Use actual source `toNativeSite` injective from existing siteEquiv/native coordinates and ordered axes sorted, not original all 16 orientation surrogate. At physical selector t≪1 and rsel>0 delay gives actual hR≥0, otherwise empty query if radius<0. Four stored links per query give ≤4×this card for actual raw reads, no volume. This is actual query budget O_L(log(2/t)^4); projected dependency halo radius uses actual nested floor hard-soft parent and each stored link's endpoints (distance +1). No shrinking original declared support; extra negative checks across graph preserved, as earlier B1-T12 support note. Lean source unreplayed; exact compiled donor original geometry.


## 11:02 precise existing symmetry/axis injection donor (no duplicate nativeSup proof)

OriginalActualNativeOwnerFineCount851.lean line 21 already proves strict native `XuGap.ActualNativeOwnerFineCount851.nativeSupSymm`; imported by OriginalActualGeneratedSeedGeometry851. Reuse it in registeredQuery_eq_ball instead of the fresh reverse proof. Also OriginalActualStoredFaceSelectorPrice851.lean `anchorInjective` is already native actual tuple coordinate injection. Local precompiled dependencies b1-native432/OriginalActualNativeOwnerFineCount851.olean and OriginalActualStoredFaceSelectorPrice851.olean, no new heavy path imports. Actual registeredFaceDistance is definitionally faceDist applied to actual GeneratedSeedGeometry851.toNativeSite, definitionally same stored anchor.

Actual sorted pair injection can be small standalone lemma, directly instantiated by existing RegisteredFace (site, HistTwo) since HistTwo def = subtype of Finset Fin4 card2, not enumerate arbitrary all-16 axes. Use exact min/max and original sorted typed bank:

~~~lean
import OriginalActualStoredFaceSelectorPrice851
import OriginalActualNativeOwnerFineCount851
import ActualNegativeSelectorRadius432

noncomputable section
namespace ActualNegativeSelectorStoredFaceBudget432
open XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualStoredFaceSelectorPrice851

abbrev TwoAxis := {I : Finset (Fin 4) // I.card = 2}
def axes (I : TwoAxis) : Fin 4 × Fin 4 :=
  (I.val.min' (Finset.card_pos.mp (by omega : 0 < I.val.card)),
   I.val.max' (Finset.card_pos.mp (by omega : 0 < I.val.card)))

theorem axes_mem (I : TwoAxis) : (axes I).1 ∈ I.val ∧ (axes I).2 ∈ I.val := by
  unfold axes
  constructor
  · exact Finset.min'_mem _ _
  · exact Finset.max'_mem _ _

theorem axes_ne (I : TwoAxis) : (axes I).1 ≠ (axes I).2 := by
  intro h
  have hs : I.val ⊆ { (axes I).1 } := by
    intro x hx
    have hl : (axes I).1 ≤ x := by
      exact Finset.min'_le _ _ hx
    have hu : x ≤ (axes I).2 := by
      exact Finset.le_max' _ _ hx
    rw [←h] at hu
    exact Finset.mem_singleton.mpr (le_antisymm hu hl)
  have hc := Finset.card_le_card hs
  rw [I.property,Finset.card_singleton] at hc
  omega

theorem axes_set (I : TwoAxis) : I.val = {(axes I).1,(axes I).2} := by
  have hs : ({(axes I).1,(axes I).2} : Finset (Fin 4)) ⊆ I.val := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (axes_mem I).1
    · exact (axes_mem I).2
  symm
  apply Finset.eq_of_subset_of_card_le hs
  rw [I.property]
  simp [axes_ne I]

theorem axes_injective : Function.Injective axes := by
  intro I J h
  apply Subtype.ext
  rw [axes_set I,axes_set J,h]

variable {n : ℕ} [NeZero n]
abbrev RF := StoredSite (n:=n) × TwoAxis
def rfAnchor (p : RF (n:=n)) : Site n := anchor p.1
def rfOrient (p : RF (n:=n)) : Fin 4 × Fin 4 := axes p.2

theorem rfInjective :
    Function.Injective (fun p : RF (n:=n) => (rfAnchor p,rfOrient p)) := by
  intro p q h
  apply Prod.ext
  · exact anchorInjective (congrArg Prod.fst h)
  · exact axes_injective (congrArg Prod.snd h)

theorem rfQuery_eq_ball (p : RF (n:=n)) (t r : ℝ) :
    ActualNegativeSelectorRadius432.query t r (faceDist rfAnchor) p =
      XuGap.ActualFailedSelectorWitnessPrice851.ball (faceDist rfAnchor) p
        (r * Real.log (2/t)) := by
  classical
  ext q
  rw [ActualNegativeSelectorRadius432.query_mem]
  simp only [XuGap.ActualFailedSelectorWitnessPrice851.ball,Finset.mem_filter,
    Finset.mem_univ,true_and,faceDist]
  rw [XuGap.ActualNativeOwnerFineCount851.nativeSupSymm (rfAnchor q) (rfAnchor p)]

theorem rfQueryCard (p : RF (n:=n)) (t r : ℝ)
    (hR : 0 ≤ r * Real.log (2/t)) :
    ((ActualNegativeSelectorRadius432.query t r (faceDist rfAnchor) p).card : ℝ)
      ≤ 256 * (1 + r * Real.log (2/t)) ^ 4 := by
  rw [rfQuery_eq_ball]
  exact faceBallCard rfAnchor rfOrient rfInjective p _ hR

end ActualNegativeSelectorStoredFaceBudget432
~~~

Important robust tactic precision: in axes definition, `omega` does not automatically bring I.property (unless elaborator unfolds subtype in context). Write `(by have hh := I.property; omega : 0 < I.val.card)` explicitly. In axes_ne min/max inequalities type may need `change I.val.min' _ ≤ x` / max then exact (proof irrelevance ensures same nonempty witness). If `simp [axes_ne I]` at card two doesn't close because `I.card` already rewritten, `rw [Finset.card_insert_of_notMem (by simpa using axes_ne I), Finset.card_singleton]`; exact Nat arithmetic. No native replay. Since actual registeredFaceDistance uses only anchor, rfQueryCard is directly definitional for RegisteredFace and actual same radius, independent of actual axis function in registration. No substitute face roster: RF definition matches actual RegisteredFace via abbrev chains.

If parent budget is projected support, physical faces' coordinate anchor offsets ≤R; actual stored-link positions within one unit and endpoints within two units, so containing lifted coordinate box grows from R to R+2 before actual hard+soft parent. Apply true nested integer floor (ceil of displacement/(2L)+1). One exact query has four stored links; union read size ≤4*card query via Finset.card_biUnion_le and faceReads.card≤4; repeated reads never duplicate seed multiplicity. When component spans many rows, take union of literal masks per requested actual row before graph, not product query count. 

## 11:04 next literal ratio-read supplier: first carry/pull columns and copied/full distinction

Exact actual `registeredFirstInput` (d01-target-native/ActualPhysicalRowMatrixRegistration432.lean lines179–218): physical first fine ell uses U; mixed M_f uses Ubar; final M_n and ellc use W. Copy-chart Input is obtained by supplying true copied U in first field, not dropping raw/current separate Inputs. Original `OriginalActualSixPhysicalRows851` literal carry/pull:
`carry D(q)=if q.2.1=0 then clamp D.tc (D.rc q.1)*D.coarse q else if D.maskc q.1 then D.coarse q else 0`;
`pull D = D.M *ᵥ carry D`. This is the only coarse carry used inside affine raw offset; N complement is separate physical energy row, not pull. Fine mask belongs fineBase, not rawAffineCoeff. Full original ratio remainder nevertheless uses true fine/coarse selector and both bases.

For one actual first parent input row a=(fine face/component/color) or (noise bond/color), exact structural candidate c∈CC is:
* fine: there exists u in **literal** bounded lift Fin4→Fin(2R+1). z=boundedLiftVector R u, px=siteEquiv (N*2) cutFine f.site, mid=siteEquiv N cutN inverse hardMidParent N px, residue re=registeredResidue L mid, r=actualCenteredMidResidue L re, e=registeredHardParity N px. Candidate iff registeredCellHit (nativeCenteredParent L mid) z c.face.site AND canonicalRoute(2*registeredMixedDisplacement L r z−e).length≤R. Both conditions exactly registeredFirstMf and actualPrescribedGaugePathCoefficient; preserve every such u, not shortest displacement or nonzero coefficient. Complete M_f value reads all those signed canonical stored edges on Ubar starting fine face.site. End coarse parent condition is actual lifted modular condition, no use of arbitrary radius.
* noise: candidate iff actualCanonicalLiftLabels (R/(2L)) bond.site c.face.site nonempty. Complete M_n value reads those actual W paths. Its route length measured at output spacing, not hard fine spacing.
For each c in candidate bank, direct carry reads rc (actual W face chord) and direct coarse curvature (same four W stored links), fixed tc/cdc and actual clamp. Secondary carry reads every actual coarseMaskReads X c.face above (radius ≤rsel log(2/tc)), including negative queries, then actual ellc transported coefficient at every source q whose lift at R/(2L) succeeds, plus raw four W plaquette links q. Retain all candidate secondary reads at fixed held support if derivative/branch variable; numerical zero ellc or false mask does not prove constant zero in neighborhood. Candidate path data fixed by actual geometry, one W and same copied Ubar. No new selected coordinate simply from held path.

Lean core source attached to actual physical registration (large imports, root replay later):
~~~lean
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalRowPriceBinding851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)

def firstMfLiftOK (step:ActualOrdinaryHistoryStep)
    (cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (R:ℕ)(x:Site (N*2).val)(y:Site M.val)
    (u:Fin 4→Fin(2*R+1)):Prop :=
  let z:=boundedLiftVector R u
  let px:=siteEquiv (N*2) cutFine x
  let mid:Site N.val:=(siteEquiv N cutN).symm (hardMidParent N px)
  let re:=registeredResidue step.L step.hL mid
  let r:=actualCenteredMidResidue step.L re
  let e:=registeredHardParity N px
  registeredCellHit (nativeCenteredParent step.L mid) z y ∧
    (canonicalRoute (fun i=>2*registeredMixedDisplacement step.L r z i-((e i).val:ℤ))).length≤R

def firstMnLiftOK (step:ActualOrdinaryHistoryStep)
    (R:ℕ)(x y:Site M.val)
    (u:Fin 4→Fin(2*(R/(2*step.L))+1)):Prop :=
  let p:=canonicalRoute (boundedLiftVector (R/(2*step.L)) u)
  p.length≤R/(2*step.L) ∧ endSigned x p=y

def firstCarryColumns (step:ActualOrdinaryHistoryStep)
    (cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(R:ℕ)
    (a:InputRow (RegisteredFace (N*2).val) (RegisteredBond M.val)):
    Finset (CC (RegisteredFace M.val)) := by
  classical
  exact Finset.univ.filter fun c=>
    match a with
    | .inl f=>∃u,firstMfLiftOK N M step cutFine cutN R f.1.1 c.1.1 u
    | .inr q=>∃u,firstMnLiftOK M step R q.1.1 c.1.1 u

theorem firstMfZeroOutsideLift (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)
    (step:ActualOrdinaryHistoryStep)(cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (Ubar:Config (N*2).val)(R:ℕ)(x:Site (N*2).val)(y:Site M.val)
    (a b:HistDoubledTwo)(ca cb:Fin 3)
    (hz:¬∃u,firstMfLiftOK N M step cutFine cutN R x y u):
    registeredFirstMf N M h s step cutFine cutN Ubar R x y a b ca cb=0:=by
  classical
  unfold registeredFirstMf
  apply Finset.sum_eq_zero
  intro u _
  have hn:¬firstMfLiftOK N M step cutFine cutN R x y u:=
    fun hp=>hz ⟨u,hp⟩
  dsimp [firstMfLiftOK] at hn
  dsimp only
  simp only [actualFirstMfPhysicalPath,actualPrescribedGaugePathCoefficient]
  split_ifs with hcell hlen
  · exact False.elim (hn ⟨hcell,hlen⟩)
  · rfl
  · rfl

theorem firstMnZeroOutsideLift (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(W:Config M.val)(R:ℕ)
    (a:BC (RegisteredBond M.val))(b:CC (RegisteredFace M.val))
    (hz:¬∃u,firstMnLiftOK M step R a.1.1 b.1.1 u):
    registeredMn S step c W (R/(2*step.L)) a b=0:=by
  classical
  unfold registeredMn actualCanonicalGaugeCoefficient
  apply Finset.sum_eq_zero
  intro u _
  have hn:¬firstMnLiftOK M step R a.1.1 b.1.1 u:=fun hp=>hz ⟨u,hp⟩
  dsimp [firstMnLiftOK] at hn
  dsimp only
  simp [hn]

theorem firstCarryMZero (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)
    (step:ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)
    (cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (U Ubar:Config (N*2).val)(W:Config M.val)(Q:RegisteredBond M.val→SU2)(R:ℕ)
    (a:InputRow (RegisteredFace (N*2).val) (RegisteredBond M.val))
    (c:CC (RegisteredFace M.val))
    (hc:c∉firstCarryColumns N M step cutFine cutN R a):
    (registeredFirstInput N M h s step v cutFine cutN U Ubar W Q R).M a c=0:=by
  classical
  cases a with
  | inl f=>
    change registeredFirstMf N M h s step cutFine cutN Ubar R f.1.1 c.1.1
      (registeredDoubledFace f.1.2 f.2.1) (registeredDoubledFace c.1.2 c.2.1) f.2.2 c.2.2=0
    exact firstMfZeroOutsideLift N M h s step cutFine cutN Ubar R _ _ _ _ _ _
      (by simpa [firstCarryColumns] using hc)
  | inr q=>
    change registeredMn actualHardTwoPoleSplit step (actualFirstSoftRowConstants h s)
      W (R/(2*step.L)) q c=0
    exact firstMnZeroOutsideLift M actualHardTwoPoleSplit step
      (actualFirstSoftRowConstants h s) W R q c (by simpa [firstCarryColumns] using hc)
~~~
Then exact pull sum over firstCarryColumns (not arbitrary full univ) by:
~~~lean
theorem firstPullFormula (h:ActualHardRowConstants)(s:ActualFirstSoftConstants)
    (step:ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)
    (cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (U Ubar:Config (N*2).val)(W:Config M.val)(Q:RegisteredBond M.val→SU2)(R:ℕ)
    (a:InputRow (RegisteredFace (N*2).val) (RegisteredBond M.val)):
    let X:=registeredFirstInput N M h s step v cutFine cutN U Ubar W Q R
    pull X.eval a =
      ∑ c∈firstCarryColumns N M step cutFine cutN R a, X.M a c * carry X.eval c := by
  classical
  dsimp only
  simp only [pull,Matrix.mulVec,dotProduct]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro c _ hc
  change (registeredFirstInput N M h s step v cutFine cutN U Ubar W Q R).M a c *
    carry (registeredFirstInput N M h s step v cutFine cutN U Ubar W Q R).eval c=0
  rw [firstCarryMZero N M h s step v cutFine cutN U Ubar W Q R a c hc,zero_mul]
end
end Step17Source.Occupied.HardTwo
~~~
Source-only actual registered symbols not currently replayed; firstMf split_ifs labels may need explicit by_cases on hcell, then hlen, and `simp [hcell,hlen,actualFirstMfPhysicalPath,actualPrescribedGaugePathCoefficient]`. The exact candidate predicates and types verified source. This is direct structural restriction of actual M(p,c), not arbitrary generic support premise. Next read-locality is sum_congr on these same lifts + actual gaugeTransportEntryActualReads. The attached original row cost bound still uses absolute path sums and same original seed witnesses. A full ratio E=A Csym−I uses every such requested actual affine row at patch/Gram neighbors, not just numerical endpoint colors. Existing exact B1-T12 note §§4–7 now connects this pull source to full A,j,E, mean, ordered ratio chain. No native or complete Hreg claim.


Scope: exact analytical source and native-client candidates. Independent Author/B1 peer review of applicable source claims; no full native row registration or gate score credit.
