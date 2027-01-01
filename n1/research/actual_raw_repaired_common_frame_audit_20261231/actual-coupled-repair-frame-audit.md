# Actual occupied raw-column vs repaired-reference tree-gauge mismatch and exact common-frame correction (source audit)

Original same-grid U01 (also affects compound variants using independent repaired vs raw tree gauges). Exact original sources at 4f09814d: overlap_occupied_repair_dec24.md §1–3, overlap_occupied_integrand_dec24.md blob2d7533… §1 p1, overlap_occupied_curvature_dec24.md §1/§2, overlap_occupied_regions_dec24.md §1, Determinant(2). No claim that actual theorem fails; specific missing registration in use of common-pair compression bound and exact correction below. Peer pending. 

## 1. The actual source distinction and precise algebra

Use original coarse reference Ustar, true fixed auxiliary forest of centered odd coarse cells, root identity. For any raw fine configuration V, let h_V(x)=V(tree path root→x) (transport endpoint to root), h_V(root)=1. Gauge convention links transform by t_x U_xy t_y^-1. Then h_V·V has all tree links identity. For repaired fine Vstar define h_* similarly. Let Urep=actual centeredReplica Ustar. For ANY input array X, define C(X)=relative clip of h_X·X against Urep in its own tree gauge, as Repair(1) (a matrix near replica), then undo:
  ℒ(X)=h_X^-1 · C(X).
On EVERY internal tree edge both h_X·X and replica are 1 so C(X) tree links exactly1; consequently the physical path of ℒ(X) along each chosen internal tree equals h_X(x) exactly. This follows by gauge inversion and root h_X(root)=1. Repair(2) separately proves cap of ℒ(X) for links, plaquettes and positive straight roots relative Ustar, independent X. This does NOT compare relative tree frames of two different inputs.

Original Integrand §1 explicitly chooses auxiliary S in tree gauge of RAW V, i.e. S=S(ℒ(V)), while P_0=P(V_f), V_f=ℒ(Vstar), old graph from same V_f. The actual common output Ustar fixed. A common-pair comparison of S and P needs a single local color reference: in gauge h_V, Vcolumn=C(V), but V_f becomes (h_V h_*^-1)·C(Vstar). The relative rotation d_x=h_V(x)h_*(x)^-1 can be arbitrary away from roots. Around a fine tree edge, C(V) and C(Vstar) are both identity, while the transformed V_f is d_x d_y^-1. Thus even at exactly trivial replica, no bound on raw-vs-reference internal relative link/path follows from individual (2).

This is the algebraic gap: original Curvature §1 defines one pair and its color covariantization takes transports on that fine pair; its grouped square/path integral relative estimates use a common fine gauge. The fact both separate fields obey (2) is insufficient to apply that proof unchanged to P(V_f), S(Vcolumn). The exact matrix formula (Determinant(2)) remains true with arbitrary S and state, even singular. What is missing is use of protected compressed inverse/graph/closed log before actual local change-of-reference. No inference from merely two arbitrary gauges; actual coupled law example next.

## 2. Actual coupled-law relative frame can be O(1) on a failed interior cell

Pin original Repair §1: cell widths≥C0, finite number of color passes, each bond assigned on pass of cell containing its midpoint in relative interior. Process lower dimensional boundaries first. A failing cell extends boundary fits and chooses the FIRST frame from a fixed finite 1/C0-net passing its boundary test at (K+2)/C0; frame may be chosen freely on interior sites when looking for that boundary fit. Set assigned interior bonds to its pure-gauge differences. Passing cells retain original bonds. See literal Repair lines110–126. Fix actual instruction/cell choices and site frame g (take identity as one legitimate array, no probability claim yet). Choose a 4-cell of actual width≥C0, a selected coarse root and an interior fine tree site away from boundary/other cell reads. Take C0 sufficiently large relative chosen L, fixed fit constants and desired original small positive collar; repair is allowed to choose C0 this large when ensuring tiny η. Choose a small SU2 angle ε with 4R/C0 < chord(exp εX) < 1/240, R=max actual finite pass fit constants fixed before C0. Put one nontrivial link exp εX deep inside chosen 4-cell and identity elsewhere. Select a plaquette using it entirely interior. All plaquette chord deviations small enough for actual raw collar support: at u with chord(u)<1/240, v=u (or identity) near one factor of collar integral, both cutoff bumps positive by continuity and Haar support; all other local plaquettes identity. Thus positive native gaugeDensity on this physical configuration. This input cell CANNOT pass any permitted raw fit of accuracy ≤R/C0: a gauge transformed loop of four links each within R/C0 of identity would have chord≤4R/C0 by triangle inequality, contradict chosen plaquette. Boundary raw links identity, so all lower-dimensional boundary data unchanged and pass their exact identity tests; even if actual net selects nonidentity boundary fit, those choices are fixed by same boundary inputs.

Now vary the RAW fine links by any gauge γ supported strictly in the interior of this failed cell, equal1 at coarse roots and on all boundary/previous cell-assigned endpoints and their retained reads. Keep the actual repair site-frame g and instructions fixed (this is NOT simultaneous gauge transformation of the repair inputs). Every raw plaquette chord remains identical. The failed raw fit remains impossible by same chord certificate. The actual boundary data and previous assignments remain unchanged. For this cell, once it fails, its first passing *boundary* fit and assigned interior pure-gauge links are therefore independent of this raw interior change. Thus Vstar on this entire assigned interior cell is SAME for all these γ. This uses literal failed-cell branch, not arbitrary unrelated gauges. If a comparison needs further neighboring cell values, restrict to fine root/tree paths wholly interior. Choose physical W fixed; original normalized noise density has positive value for every coarse W, regardless predictor tags, so this raw field and coarse choice belong to actual forward support. Coarse repair independent physical lattice unchanged.

For actual h_{γ·V}(x)=h_V(x)γ_x^-1 at the chosen fine nonroot x (root γ=1), h_*(x) fixed. Relative d_x can be made any SU2 by choosing γ_x appropriately. In particular pick γ_x so Ad(d_x) is a half-turn (operator distance 2 from identity), all other independently varying selected interior site γ arbitrary as desired. Both clipped arrays still obey Repair(2), because true theorem is valid for every raw input. Their tree root path adjoint factors at that x nevertheless differ by operator norm2. This is a concrete ACTUAL coupled repair-path mismatch even with arbitrarily small individual clipping cap. Exact identity of old P frame and raw S frame cannot be claimed on this source. A single Haar-site-frame array g=I suffices to refute a pointwise inference; for an a.e. claim, same construction can be carried out for generic fixed g by applying the interior variation in its gauged input (boundary fixed), and strict failing-loop inequality/finite branch likelihood. This note does NOT yet prove actual compressed A singular or disprove a separate uniform inverse theorem with a new argument. To prove singularity or uniform-CL failure actual envelope over a whole large failed cell and all coarse roots would be needed. The precise proven obstruction is genuine O(1) relative transport on actual fixed supported branch.

Caveat: choose physical period and actual repair cell wide enough, and choose C0 before its finite net per actual original freedom. If fixed selected C0 were too small to admit 4R/C0<1/240, this concrete construction wouldn't be justified at that C0; original cap C0 can be arbitrarily enlarged, but verify actual selected implementation constants before claiming its specific frozen history exhibits this example. Even then the abstract separate-(2) implication is invalid.

## 3. Exact root-fixed common-frame registration: retain physical raw S and original law

There is a direct, reversible auxiliary correction with NO change to physical raw/repair/forward law. Keep original V, Vstar, Ustar and S(ℒ(V)) exactly. Define canonical relative ROOT-FIXED gauge
  g_rel(x)=h_V(x)^-1 h_*(x),  g_rel(root)=1,
  V_f^c := g_rel · V_f = h_V^-1 · C(Vstar).
Thus in the actual raw tree gauge h_V, both Vcolumn and V_f^c are respectively C(V), C(Vstar), both close linkwise to SAME replica Urep by 2d0 (in operator chord). In particular their difference is ≤4d0 on every link within common frame, both capped plaquettes and root transports preserved from Repair(2). Their straight fine root paths unchanged from gauge g_rel=1 at roots. For any fine path length d, exact telescope of unitary factors gives ≤4d0 d same-gauge difference. The actual transfer Curvature proof may use V_f^c for its P, C0 graph, and S(Vcolumn): choose common reference color transport and insert a Vcolumn vs V_f^c discrepancy at each S path, costing ≤C_L d0 (fixed L and actual m smooth width). This is precisely the missing comparison; can shrink actual d0 in original allowed order to fit original δ_L and relative norm. No arbitrary gauge change of physical fine field or tests. Do not claim original Curvature theorem literally accepts two different fields without this one extra bounded discrepancy estimate.

Exact reference-state changes: P(V_f^c)=G_rel P(V_f) G_rel^-1 by actual gauge covariance of old projector, and stationary graph I,C likewise transform (I scalar invariant). G_rel is the real adjoint color action at fine spin slots, commutes with fixed chirality and preserves quaternionic pairing. Dress v_0^c as original state on V_f^c (paired orientations choose same compatible gauge frame). Original Regions(1) gives exact change from v_0^c to v_1 on Vstar: join all changed links into regions using their physical plaquette incidence, retain actual order and every complete negative membership/frame/path read. Every hybrid plaquette equals one endpoint, so actual admissibility/rank/invertible local rotation source unchanged. Then
  C_S E_{P1}(F) v1 = C_S E_{P1}(F) Q^c_k ... Q^c_1 v0^c.
S is literally the previously chosen raw smooth auxiliary column. Thus old physical unnormalized numerator and common scalar remain exactly same (no new gauge kernel, no independent repair or chosen M). On the actual cap, evaluate via actual compressed inverse using P(V_f^c) and S(Vcolumn). This yields exact original output ket pointwise. The original unmasked stationary identity chart has Vstar=V (repair inactive) and h_V=h_*, so g_rel=1, this correction changes NOTHING to its free/curved stationary jet or bare fitted convention. Full output polynomial relative to same retained output v_s, evaluated via true E_H excitation algebra, is unchanged by exact reference comparison. However individual local selected Γ activities, connected decomposition, or finite fitted columns defined by their grouping may require an explicit re-registration; do NOT infer all old numerical M_s equal merely from stationary agreement. To keep exact original selected chain, prove equality of its specific signed grouped projection or adopt this as an explicitly corrected auxiliary construction, while original physical observables/regulator unchanged. This is internal proof correction only, no score claim.

Support locality: g_rel(x) uses actual two tree path banks from root to x, length≤4L. If raw fine repair leaves all links along tree unchanged, h_V=h_* and g_rel=1. If relative rotation changes a link then some endpoint tree path has changed Vstar; these lie in actual fixed repair window/hard failed test neighborhoods. Enlarge actual Regions changed support to include full tree block and actual path reads, plus actual separate clip reads. At fixed L and fixed repair geometry constants, number of extra changed sites/reads ≤C_{L,repair} per actual failed test (same Repair §3 grouping) because each tree block finite, overlap bounded. No nonlocal global gauge transformation. The original Regions exponential cost e^{C_L h²Σ |S_j|} then has enlarged fixed constant and can be paid by original owner/hard reserve if original choice order allowed constants fixed before small g. Quantitative same-chart rare/hard and marked derivative source still required; do not apply raw cap to arbitrary large gauge difference or differentiate Borel repair. Held derivative: g_rel depends on raw smooth tree path and fixed actual retained repaired field branch; if hard read, hold physical argument as original (12.6), or price actual repair test derivatives by legal original source. 

The correction can be expressed with existing native old functions exactly (D01 ActualOccupiedHeldPhysicalRepairPair432): actualAuxiliaryUndoFrame X forest=(signedTransport X root path)^-1; hence g_rel(x)=actualAuxiliaryUndoFrame V x * (actualAuxiliaryUndoFrame Vstar x)^-1. Then V_f^c=gaugeFrame g_rel pair.Vf, keep pair.Vcolumn and pair.Ustar unchanged. Native gaugeFrame action and actual tree path telescope prove exact common-frame cap/reconstruction, using old same-grid Config and no Paper conversion. Concrete source pending peer; no native replay.

## 4. Native exact common-frame correction source and cap (source-only)

Use existing strict OriginalActualRepairedGaugeFrame851.gaugeFrameRoute/gaugeFramePlaquetteChord/gaugeFrameRootRoute, OriginalActualRepairClippedField851.clippedFieldRelative, OriginalActualRepairPathCompatibility851.nativeChordMul/chordInv/chordConj/actualRouteRelativeChord. The actual forest comes from original ActualOccupiedHeldPhysicalRepairPair432. No new clipped projection assumption.

```lean
import ActualOccupiedHeldPhysicalRepairPair432
import OriginalActualRepairPathCompatibility851

noncomputable section
namespace XuGap.ActualOccupiedCommonTreeGauge432
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
  ActualRepairedGaugeFrame851 ActualRepairCompatiblePair851
  ActualRepairClippedField851 ActualRepairPathCompatibility851
  ActualNativeSignedRootedPredictor851 ActualNativeQuaternionChord851
open Step17Source.Occupied.Marked
variable {n m:ℕ}[NeZero n][NeZero m]

def relativeTreeGauge (V Vstar:Config n)(F:ActualAuxiliaryForestPaths n)(x:Site n):SU2:=
  actualAuxiliaryUndoFrame V F x * (actualAuxiliaryUndoFrame Vstar F x)⁻¹

theorem relativeTreeGauge_root (V Vstar:Config n)(F:ActualAuxiliaryForestPaths n)
    (x:Site n)(hx:F.root x=x):relativeTreeGauge V Vstar F x=1:=by
  simp [relativeTreeGauge,actualAuxiliaryUndoFrame_root _ _ _ hx]

theorem commonGaugeFrameComp (g h:Site n→SU2)(U:Config n):
    gaugeFrame g (gaugeFrame h U)=gaugeFrame (fun x=>g x*h x) U:=by
  funext e
  unfold gaugeFrame
  group

def commonTreeFineGauge (L:ℕ)(Ustar:Config m)(V Vstar:Config n)
    (F:ActualAuxiliaryForestPaths n)(d0:ℝ)(χ:ℝ→ℝ):Config n:=
  gaugeFrame (relativeTreeGauge V Vstar F)
    (repairedFine L Ustar Vstar (actualAuxiliaryUndoFrame Vstar F) d0 χ)

def rawTreeColumnGauge (L:ℕ)(Ustar:Config m)(V:Config n)
    (F:ActualAuxiliaryForestPaths n)(d0:ℝ)(χ:ℝ→ℝ):Config n:=
  repairedFine L Ustar V (actualAuxiliaryUndoFrame V F) d0 χ

theorem commonTreeFineGauge_exact (L:ℕ)(Ustar:Config m)(V Vstar:Config n)
    (F:ActualAuxiliaryForestPaths n)(d0:ℝ)(χ:ℝ→ℝ):
    commonTreeFineGauge L Ustar V Vstar F d0 χ=
      gaugeFrame (actualAuxiliaryUndoFrame V F)
        (clippedField (gaugeFrame (fun x=>(actualAuxiliaryUndoFrame Vstar F x)⁻¹) Vstar)
          (centeredReplica L Ustar) d0 χ):=by
  unfold commonTreeFineGauge repairedFine
  rw [commonGaugeFrameComp]
  congr 1
  funext x
  simp [relativeTreeGauge,mul_assoc]

theorem commonFrameRelativeChord (g:Site n→SU2)(A B:Config n)(l:Link n):
    chord (gaugeFrame g A l*(gaugeFrame g B l)⁻¹)=chord (A l*(B l)⁻¹):=by
  have h:gaugeFrame g A l*(gaugeFrame g B l)⁻¹=
        g l.1*(A l*(B l)⁻¹)*(g l.1)⁻¹:=by unfold gaugeFrame; group
  rw [h,chordConj]

theorem clippedCommonRelative (A B R:Config n)(d0:ℝ)(hd:0≤d0)
    (χ:ℝ→ℝ)(hχ:∀s,0≤χ s∧χ s≤1)(l:Link n):
    chord (clippedField A R d0 χ l*(clippedField B R d0 χ l)⁻¹)≤4*d0:=by
  let a:=clippedField A R d0 χ l
  let b:=clippedField B R d0 χ l
  have ha:chord (a*(R l)⁻¹)≤2*d0:=clippedFieldRelative A R d0 hd χ hχ l
  have hb:chord (b*(R l)⁻¹)≤2*d0:=clippedFieldRelative B R d0 hd χ hχ l
  have h:=nativeChordMul (a*(R l)⁻¹) (R l*b⁻¹)
  have he:(a*(R l)⁻¹)*(R l*b⁻¹)=a*b⁻¹:=by group
  have hf:R l*b⁻¹=(b*(R l)⁻¹)⁻¹:=by group
  rw [he,hf,chordInv] at h
  change chord (a*b⁻¹)≤4*d0
  linarith

theorem actualCommonTreeLinkCap (L:ℕ)(Ustar:Config m)(V Vstar:Config n)
    (F:ActualAuxiliaryForestPaths n)(d0:ℝ)(hd:0≤d0)
    (χ:ℝ→ℝ)(hχ:∀s,0≤χ s∧χ s≤1)(l:Link n):
    chord (commonTreeFineGauge L Ustar V Vstar F d0 χ l*
      (rawTreeColumnGauge L Ustar V F d0 χ l)⁻¹)≤4*d0:=by
  rw [commonTreeFineGauge_exact]
  unfold rawTreeColumnGauge repairedFine
  rw [commonFrameRelativeChord]
  exact clippedCommonRelative _ _ _ d0 hd χ hχ l

theorem actualCommonTreePathCap (L:ℕ)(Ustar:Config m)(V Vstar:Config n)
    (F:ActualAuxiliaryForestPaths n)(d0:ℝ)(hd:0≤d0)
    (χ:ℝ→ℝ)(hχ:∀s,0≤χ s∧χ s≤1)(x:Site n)(p:List Step):
    chord (signedTransport (commonTreeFineGauge L Ustar V Vstar F d0 χ) x p*
      (signedTransport (rawTreeColumnGauge L Ustar V F d0 χ) x p)⁻¹)≤
        (p.length:ℝ)*(4*d0):=
  actualRouteRelativeChord _ _ _ _ _ (actualCommonTreeLinkCap L Ustar V Vstar F d0 hd χ hχ)
end XuGap.ActualOccupiedCommonTreeGauge432
```

Add open ActualReplicaPlaquette851 for centeredReplica; actual native group tactic from imported modules. Use exact actualAuxiliaryUndoFrame_root signature, simp [relativeTreeGauge,...] works because both root values1. commonTreeFineGauge_exact uses group composition, no hidden gauge orientation. For support identity if V=Vstar on actual F.route x stored reads, actualAuxiliaryUndoFrame identical by finite path multiplication, so relative gauge=1 there. This gives native concrete physical per-link/path relative cap, not merely generic theorem. On actual old cap P, raw S changed against same corrected reference color; actual curved compression perturbation proof can now absorb one extra finite L path discrepancy. Native replay still needed.

## 5. Exact primary failure branch and positive-measure strengthening

U10 independently NARROW ACCEPT §§1–3. Read exact primary pp944–945, lines51055–51110: retention test fit to ALL original links at accuracy 1/C0 (we used stronger 4R/C0 failure), closed compact condition; failing cell chooses first net member satisfying boundary accuracy (K+2)/C0, independent of interior raw field; assigned interior links pure gauge. Original overlap Repair §1–2 explicitly shrinks cap relative to old raw w, unlike donor's separate bare support free of marks. Original Repair chooses 4R/C0 below η, and η itself <δ_L/8 and can be chosen <1/240 at fixed L. Thus if these actual cap choices enforced, interval (4R/C0,1/240) exists already, without arbitrary post-net enlargement. The strict failed-plaquette inequality defines open raw event of positive Haar measure (one-edge construction), localized well inside actual fixed 4-cell. Instruction geometry is lattice-only; choose any actual allowed fixed geometry with such interior and root, and positive probability selection of those finite labels. Site frame g may be arbitrary fixed: raw gauge transforms supported inside cell change gauged inputs via conjugate interior transform, identity boundary, so failing and boundary-only output remain unchanged. No dependence on open stability of net's first member.

Let γ vary Haar at selected one interior nonroot site with its closed relevant neighborhood in cell, identity at other sites and all coarse roots. Conditional on the actual failing input event, product raw Haar invariant under each fixed local γ; Wilson/collar gauge density invariant. Original physical root-fixed predictor covariance, including actual shared fallback tags and same inversion, leaves coarse Q and all forward likelihoods unchanged. Coarse W arbitrary actual noise support and independent repair tags; coarse kernel positive. The kept site-frame g reference independent; do NOT transform it. As proved §2, Vstar tree paths in interior unchanged by this raw variation while h_V(x)→h_V(x)γ_x^-1. Hence conditional Haar averaging over γ makes d_x=h_V h_*^-1 range through all SU2 up to left/right translations. The set with ||Ad(d_x)−I||>1 has strictly positive Haar probability. Tonelli using invariance under each fixed γ yields positive measure of actual raw failing event with O(1) mismatch under the same forward reference law, not only one g=I null array. Original per-chart compression bounds are needed before final fermion integration. For positive underlying physical bare density as well, free finite all-AP old overlap vacuum is nonzero, and along one-edge small admissible path its analytic Pf vacuum remains nonidentically zero; choose ε in the open failure interval away from isolated zeros and a small neighborhood. Gauge variation preserves it. This last extra observation needs exact native old vacuum analytic lemma already supplied by old admission; the raw reference/gauge positive-measure argument does not depend on Pf.

Abstract separate-cap diagnostic (U10): pure gauge V_f=I, U*=I, Vcolumn=h^-1·I with root-fixed h repeated by residue over L-cell. At periodic spin p=0, one centered uniform box convolution makes residue weights uniform (additional boxes preserve). Choose Ad(h_r)^† c as L^4 equally spaced unit vectors in a circle, with root vector c and sum0, actual SU2 rotations about perpendicular axis. Free occupied P(0)=P_-; constant fine minus spinor color c maps by S(Vcolumn) to zero, and fine plus part zero. Thus compression A has kernel despite both separate (2) caps EXACT. This diagnostic is NOT the actual coupled-law example, and periodic spin only; actual all-AP smallest momentum→0 similarly indicates no uniform inverse from these two separate cap hypotheses alone. Keep actual failed-cell mismatch proof as the genuine coupled-source statement, separate from abstract singular example.

## 6. ROOT REPLAY minimal old-native module (does not import heavy D01 target)

Materialize as OriginalActualCommonTreeGauge851.lean in b1-native432. This exact source only imports old strict native repair modules. The actual F.root/F.route records can be instantiated from existing ActualAuxiliaryForestPaths by field projection, same values, no change of law. No D01 Paper dependency.

```lean
import OriginalActualRepairCompatiblePair851

noncomputable section
namespace XuGap.ActualCommonTreeGauge851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
 ActualNativeSignedRootedPredictor851 ActualNativeSignedPathStokes948
 ActualRepairedGaugeFrame851 ActualRepairCompatiblePair851
 ActualRepairClippedField851 ActualRepairPathCompatibility851
 ActualReplicaPlaquette851 ActualNativeQuaternionChord851
variable {n m:ℕ}[NeZero n][NeZero m]

/-- The actual SAME fixed internal-tree routes, used with raw and
repaired fine arguments, each has its literal endpoint. -/
structure CommonForest (n:ℕ)[NeZero n] where
  root:Site n→Site n
  route:Site n→List Step
  endpoint:∀x,endSigned (root x) (route x)=x
  rootPath:∀x,root x=x→route x=[]

def undoTree (U:Config n)(F:CommonForest n)(x:Site n):SU2:=
  (signedTransport U (F.root x) (F.route x))⁻¹

def relTree (U V:Config n)(F:CommonForest n)(x:Site n):SU2:=
  undoTree U F x * (undoTree V F x)⁻¹

theorem relTree_root (U V:Config n)(F:CommonForest n)(x:Site n)
    (hx:F.root x=x):relTree U V F x=1:=by
  simp [relTree,undoTree,F.rootPath x hx,signedTransport]

theorem gaugeFrame_comp (g h:Site n→SU2)(U:Config n):
    gaugeFrame g (gaugeFrame h U)=gaugeFrame (fun x=>g x*h x) U:=by
  funext e
  unfold gaugeFrame
  group

def commonFine (L:ℕ)(W:Config m)(U V:Config n)(F:CommonForest n)
    (d0:ℝ)(χ:ℝ→ℝ):Config n:=
  gaugeFrame (relTree U V F) (repairedFine L W V (undoTree V F) d0 χ)

def rawColumn (L:ℕ)(W:Config m)(U:Config n)(F:CommonForest n)
    (d0:ℝ)(χ:ℝ→ℝ):Config n:=
  repairedFine L W U (undoTree U F) d0 χ

theorem commonFine_exact (L:ℕ)(W:Config m)(U V:Config n)(F:CommonForest n)
    (d0:ℝ)(χ:ℝ→ℝ):
    commonFine L W U V F d0 χ=
      gaugeFrame (undoTree U F)
        (clippedField (gaugeFrame (fun x=>(undoTree V F x)⁻¹) V)
          (centeredReplica L W) d0 χ):=by
  unfold commonFine repairedFine
  rw [gaugeFrame_comp]
  have h:(fun x=>relTree U V F x*undoTree V F x)=undoTree U F:=by
    funext x
    simp [relTree,mul_assoc]
  rw [h]

theorem commonRelative (g:Site n→SU2)(A B:Config n)(l:Link n):
    chord (gaugeFrame g A l*(gaugeFrame g B l)⁻¹)=chord (A l*(B l)⁻¹):=by
  have h:gaugeFrame g A l*(gaugeFrame g B l)⁻¹=
        g l.1*(A l*(B l)⁻¹)*(g l.1)⁻¹:=by unfold gaugeFrame; group
  rw [h,chordConj]

theorem clippedRelative (A B R:Config n)(d0:ℝ)(hd:0≤d0)
    (χ:ℝ→ℝ)(hχ:∀s,0≤χ s∧χ s≤1)(l:Link n):
    chord (clippedField A R d0 χ l*(clippedField B R d0 χ l)⁻¹)≤4*d0:=by
  let a:=clippedField A R d0 χ l
  let b:=clippedField B R d0 χ l
  have ha:chord (a*(R l)⁻¹)≤2*d0:=clippedFieldRelative A R d0 hd χ hχ l
  have hb:chord (b*(R l)⁻¹)≤2*d0:=clippedFieldRelative B R d0 hd χ hχ l
  have h:=nativeChordMul (a*(R l)⁻¹) (R l*b⁻¹)
  have he:(a*(R l)⁻¹)*(R l*b⁻¹)=a*b⁻¹:=by group
  have hf:R l*b⁻¹=(b*(R l)⁻¹)⁻¹:=by group
  rw [he,hf,chordInv] at h
  change chord (a*b⁻¹)≤4*d0
  linarith

theorem actualCommonTreeLinkCap (L:ℕ)(W:Config m)(U V:Config n)(F:CommonForest n)
    (d0:ℝ)(hd:0≤d0)(χ:ℝ→ℝ)(hχ:∀s,0≤χ s∧χ s≤1)(l:Link n):
    chord (commonFine L W U V F d0 χ l*(rawColumn L W U F d0 χ l)⁻¹)≤4*d0:=by
  rw [commonFine_exact]
  unfold rawColumn repairedFine
  rw [commonRelative]
  exact clippedRelative _ _ _ d0 hd χ hχ l

theorem actualCommonTreePathCap (L:ℕ)(W:Config m)(U V:Config n)(F:CommonForest n)
    (d0:ℝ)(hd:0≤d0)(χ:ℝ→ℝ)(hχ:∀s,0≤χ s∧χ s≤1)(x:Site n)(p:List Step):
    chord (signedTransport (commonFine L W U V F d0 χ) x p*
      (signedTransport (rawColumn L W U F d0 χ) x p)⁻¹)≤(p.length:ℝ)*(4*d0):=
  actualRouteRelativeChord _ _ _ _ _ (actualCommonTreeLinkCap L W U V F d0 hd χ hχ)

#print axioms relTree_root
#print axioms gaugeFrame_comp
#print axioms commonFine_exact
#print axioms actualCommonTreeLinkCap
#print axioms actualCommonTreePathCap
end XuGap.ActualCommonTreeGauge851
end
```

Native tactic cautions: group may need `simp only [gaugeFrame]` instead of unfold, `rw [commonFine_exact]` matches fully applied field even under evaluation. If `simp [relTree,mul_assoc]` fails use group. This is actual physical correction in one old minimal module; no determinant inverse proof claim. Actual F.endpoint unused in root-relative chord pointwise proof, but true physical forest registered and endpoint needed for support interpretation. No replay here.
