# Actual first variable-m same-X graph/contour and three-list bank — exact lexical native source candidate

31 Dec. This closes the **numerical-definition mismatch** in corrected-first-held-native/ActualFirstHeldSameXDistinctP1432.lean: its firstWickSameXDistinctP1 currently calls the fixed-four-box actualFirstSharpPhysicalWickPrimitives. Actual first retained history is (L,m_*), not (L,4). Keep old fixed-four source for its own formula only. This is a one-stage physical source port, not arbitrary history or a completed quantitative cap. All names below are new and can coexist with old bank. Root can generate the module on a writable environment; no native replay from this read-only sandbox.

## 1. Exact formula and geometry

Let m=m_*≥1 be the chosen actual number of centered uniform spin boxes in this first stage. The entering MID band is bare Wilson, outgoing flat band is h_L(q)^{2m}/L in the original pole vector. Fine-cell alias at width1 uses actualRegularBandProjection 1 ... .smooth, which is the bare Wilson flat symbol by original Bands(3),(5) (regular at p=0), not the first raw physical curved P0. Smooth column S† first has path choice Fin m → Fin4 → Fin L, and a 24-coordinate-order permutation. Route reads the total integer offset d_i=∑_j(d_ji−(L−1)/2). Weight L^{3/2}/(24 L^{4m}); fine row x to actual centered root Ly+(L−1)/2. AP once on entire signed MID path; actual physical doubled fine/repair reads via readX. Use stride1 in all MID path *lifts* at the first stage so exact quotient /L and free inverse aligned; two-link physical expansion in read map, and actual weighted-cover rate chosen for physical dilation factor2. Coarse output band lifts stride L. Corrected same-X pair gives P0(X), S(X), H(Ustar), incoming P1(Vstar) distinct; B=1 at first, output C from true actual Gout. The free corrector uses SAME m on first outgoing H and the smooth S in Gram. Graph raw minus transported flat per complete path, corrector residual flat minus raw per complete path; both on full 3×3 color blocks, correct signs and same lift. No bare-to-filter shortcut or fixed4 direct end in this bank.

Native source generation below uses exactly the prior finite interfaces and countable color matrix algebra; no new arbitrary matrices. In particular (Gram−ζ)^−1 path corrector and contour log share same raw variable m shape, speed hi/2 exp(2πit); log coefficient −1/2 because bank is (Gram−ζ)^−1. At ζ=0 common KT also uses same shape. Gout is literal old stationary outgoing graph field, flat counterpart retains keys scaled0. Actual bare first incoming Cin=0. Full signed flat graph zero only after complete grouped lifted Fourier sums; never finite truncation equality. All output graph/contour ultimately use exact finite keep subtype, no new stochastic choice.

## 2. Reproducible exact native definition port

The source files in d01-target-native/ were pinned SHA-256 prefixes: RegularBandSymbolAndPath c3a62060; SmoothAuxiliaryColumn 7d9393cd; CountableBandPhysicalBank 5baf8932; CountableCompressionColorBank 8fbcea93; FreeCellCompressionSymbol 66661859; FreeCellEndsSymbol 18892773; CountableCorrectedCompression 6b98ab93; FirstPhysicalNeumann b794f473; PhysicalGraphAndLogBanks d3a0781a; CountableRootLog 83008b26; PhysicalWickPrimitiveBank 1d9bc00f; SharpOpenPathBank 8649e9cd; FirstHeldGraphLogFamilies a5b0ae4d. The following deterministic prefix-port recipe avoids duplicating hundreds of lines of original path branches. All exact definitions are from these files; each generated copy is distinct. Check Lean syntax after materialization, especially inferred unused section arguments and casts.

```python
from pathlib import Path
import re
src=Path("d01-target-native")
def take(file,name):
    s=(src/(file+".lean")).read_text()
    q=re.search(r"(?m)^def "+re.escape(name)+r"\b",s)
    assert q,(file,name)
    tail=s[q.start():]
    stop=re.search(r"(?m)^(?:/--|def |theorem |abbrev |end |variable |namespace |#print)",tail[1:])
    return (tail[:stop.start()+1] if stop else tail).strip()
parts=[]
def emit(s): parts.append(s.strip())
def rename(s,pairs):
    for a,b in sorted(pairs,key=lambda q:-len(q[0])):
        s=re.sub(r"\b"+re.escape(a)+r"\b",b,s)
    return s
# Variable first smooth band; exactly theta=1/M and h_M^{2m}.
F="ActualOccupiedRegularBandSymbolAndPath432"
band=["actualBandAliasVector","actualBandNonprincipal","actualBandA","actualBandH","actualBandNum","actualRegularBandSymbol","actualRegularBandProjection","actualOccupiedSpinFourier"]
bn=[(x,x.replace("actual","actualFirstVariable",1)) for x in band]
for name in band:
    s=take(F,name)
    s=s.replace("(kind:ActualOccupiedColumnKind)","(m:ℕ)")
    s=s.replace("actualBandTheta M kind","(1/(M:ℂ))")
    s=s.replace("actualBandBoxPower kind","m")
    s=re.sub(r"\bkind\b","m",s)
    emit(rename(s,bn))
# Actual variable finite box path and explicit centered normalization.
emit("""abbrev ActualFirstVariableOffsetChoice (L m:ℕ):=Fin m→Fin 4→Fin L
abbrev ActualFirstVariablePathChoice (L m:ℕ):=
  ActualFirstVariableOffsetChoice L m×Equiv.Perm (Fin 4)
def actualFirstVariableOffset (L m:ℕ)(d:ActualFirstVariableOffsetChoice L m):LiftVector:=
  fun i=>∑j:Fin m,((d j i).val:ℤ)-m*(((L-1)/2:ℕ):ℤ)
def actualFirstVariableRoute (L m:ℕ)(p:ActualFirstVariablePathChoice L m):List Step:=
  actualOccupiedOrderedRoute (actualFirstVariableOffset L m p.1) p.2
def actualFirstVariableColumnScalar (L m:ℕ):ℂ:=
  ((((L:ℝ)*Real.sqrt L:ℝ):ℂ))/((L:ℂ)^(4*m)*24)""")
s=take("ActualOccupiedCountableCompressionColorBank432","actualSmoothColorColumnBank")
for a,b in [
("actualSmoothColorColumnBank (L:ℕ)","actualFirstVariableSmoothColorColumnBank (L m:ℕ)"),
("ActualSmoothPathChoice L","ActualFirstVariablePathChoice L m"),
("actualSmoothPathRoute L","actualFirstVariableRoute L m"),
("actualSmoothTotalOffset L","actualFirstVariableOffset L m"),
("actualSmoothColumnScalar L","actualFirstVariableColumnScalar L m")]: s=s.replace(a,b)
emit(s)
# Same exact complete 3×3 band group, varying only physical symbol m.
F="ActualOccupiedCountableBandPhysicalBank432"
nb=["actualBandBlockCoeff","actualBandBlockErrorCoeff","actualBandColorTransportBank","actualBandColorErrorBank","actualBandColorProjectionBank"]
ren=[(x,x.replace("actual","actualFirstVariable",1)) for x in nb]+bn
for name in nb:
    s=take(F,name).replace("(kind:ActualOccupiedColumnKind)","(m:ℕ)")
    s=re.sub(r"\bkind\b","m",s)
    emit(rename(s,ren))
# Free cell symbol: keep bare width1 input, same variable m on column and outgoing H.
F="ActualOccupiedFreeCellCompressionSymbol432"
s=take(F,"actualCellSmoothColumn").replace("actualCellSmoothColumn (L:ℕ)","actualFirstVariableCellSmoothColumn (L m:ℕ)").replace("(L:ℂ)^16","(L:ℂ)^(4*m)").replace("ActualSmoothOffsetChoice L","ActualFirstVariableOffsetChoice L m").replace("actualSmoothTotalOffset L","actualFirstVariableOffset L m")
emit(s)
for name in ["actualCellAF","actualCellAG"]:
    s=take(F,name).replace("(L:ℕ)","(L m:ℕ)").replace("actualCellSmoothColumn L","actualFirstVariableCellSmoothColumn L m")
    emit(s.replace(name,name.replace("actual","actualFirstVariable",1)))
emit("""def actualFirstVariableCellGram (L m:ℕ)(hL:0<L)(p:HistMomentum):
    Matrix (ActualCellCompression L) (ActualCellCompression L) ℂ:=
  let AF:=actualFirstVariableCellAF L m p
  let AG:=actualFirstVariableCellAG L m p
  let P:=actualCellFineBand 1 L (by decide) .smooth p
  let H:=actualFirstVariableRegularBandProjection L hL m p
  AF*P*(actualFirstVariableCellAF L m (-p))ᵀ +
    AG*(1-H)*(actualFirstVariableCellAG L m (-p))ᵀ
def actualFirstVariableCellResolvent (L m:ℕ)(hL:0<L)(ζ:ℂ)(p:HistMomentum):
    Matrix (ActualCellCompression L) (ActualCellCompression L) ℂ:=
  (actualFirstVariableCellGram L m hL p-ζ • 1)⁻¹
def actualFirstVariableCellK (L m:ℕ)(hL:0<L)(p:HistMomentum):=
  actualCellFineBand 1 L (by decide) .smooth p*(actualFirstVariableCellAF L m (-p))ᵀ*
    actualFirstVariableCellResolvent L m hL 0 p
def actualFirstVariableCellT (L m:ℕ)(hL:0<L)(p:HistMomentum):=
  (1-actualFirstVariableRegularBandProjection L hL m p)*(actualFirstVariableCellAG L m (-p))ᵀ*
    actualFirstVariableCellResolvent L m hL 0 p
def actualFirstVariableCellEp (L m:ℕ)(hL:0<L)(p:HistMomentum):=
  actualFirstVariableCellT L m hL p*actualFirstVariableCellAF L m p
def actualFirstVariableCellEh (L m:ℕ)(hL:0<L)(p:HistMomentum):=
  actualFirstVariableCellK L m hL p*actualFirstVariableCellAG L m p*
    actualFirstVariableRegularBandProjection L hL m p""")
# Corrector: same original physical centered lookups and lift, exact variable-m Fourier integral.
s=take("ActualOccupiedCountableCorrectedCompression432","actualSpinCompressionCorrectorBank")
s=s.replace("actualSpinCompressionCorrectorBank (W L:ℕ)(hW:0<W)","actualFirstVariableCompressionCorrectorBank (L m:ℕ)")
s=s.replace("actualCellResolventFourier W L hW hL ζ z","actualFreeEndFourier (actualFirstVariableCellResolvent L m hL ζ) z")
emit(s)
# First common P0(X), S(X), H(Ustar), corrected inverse & KT. Only one physical P0.
emit("""section FirstVariablePhysical
variable (L m:ℕ)(hL:0<L)
variable (X:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (readX:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)

def actualFirstVariableS:ActualCountableColorPath (SpinSite N) (SpinSite M) Read:=
  actualFirstVariableSmoothColorColumnBank L m X cutF readX 1 a
def actualFirstVariableH:ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualFirstVariableBandColorProjectionBank L hL m Ustar cutC η K readC L a
def actualFirstVariablePairProduct (z ζ:ℂ):
    ActualCompressionRawFlatPaths (Read:=Read) (SpinCompression N M) where
  raw:=actualCompressionProductBank
    (actualFirstVariableS L m X cutF a readX)
    (actualFirstColorP X cutF a readX) ActualCountableColorPath.one
    (actualFirstVariableH L m hL Ustar cutC η K a readC) z ζ
    (actualFirstVariableCompressionCorrectorBank L m hL ζ X cutF readX a)
  flat:=actualCompressionProductBank
    (actualFirstVariableS L m (fun _=>1) cutF a readX)
    (actualFirstColorP (fun _=>1) cutF a readX) ActualCountableColorPath.one
    (actualFirstVariableH L m hL (fun _=>1) cutC η K a readC) 0 ζ
    (actualFirstVariableCompressionCorrectorBank L m hL ζ (fun _=>1) cutF readX a)
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
def actualFirstVariableResidual (z ζ:ℂ):=
  actualCompressionGroupedResidual
    (actualFirstVariablePairProduct L m hL X Ustar cutF cutC η K a readX readC z ζ)
    L X readX a
def actualFirstVariableResolvent (z ζ:ℂ):=
  actualCompressionCountableInverse
    (actualFirstVariableCompressionCorrectorBank L m hL ζ X cutF readX a)
    (actualFirstVariableResidual L m hL X Ustar cutF cutC η K a readX readC z ζ)
def actualFirstVariableKT (z:ℂ):=
  actualColorKT
    (actualFirstVariableS L m X cutF a readX)
    (actualFirstColorP X cutF a readX) ActualCountableColorPath.one
    (actualFirstVariableH L m hL Ustar cutC η K a readC)
    (actualFirstVariableResolvent L m hL X Ustar cutF cutC η K a readX readC z 0) z
def actualFirstVariableGraph
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ):=
  let H:=actualFirstVariableH L m hL Ustar cutC η K a readC
  let H0:=actualFirstVariableH L m hL (fun _=>1) cutC η K a readC
  let raw:=actualColorOutputGraph (actualFirstVariableS L m X cutF a readX) H
    (actualColorStationaryC Gout H)
    (actualFirstVariableKT L m hL X Ustar cutF cutC η K a readX readC z) z
  let flat:=actualColorOutputGraph (actualFirstVariableS L m (fun _=>1) cutF a readX) H0
    (actualColorStationaryC (Gout.scale 0) H0)
    (actualFirstVariableKT L m hL (fun _=>1) (fun _=>1) cutF cutC η K a readX readC 0) 0
  actualColorGroupedOutputGraph raw flat (fun _ _=>Equiv.refl _) L Ustar readC a
def actualFirstVariableContour (z:ℂ):ActualRootContourPathFamily (SpinCompression N M) Read where
  bank ζ:=actualFirstVariableResolvent L m hL X Ustar cutF cutC η K a readX readC z ζ
  sameShape _ _ _:=Equiv.refl _
def actualFirstVariableWickRaw (z:ℂ):ActualPhysicalWickPrimitiveBank N M Read:=
  actualBuildPhysicalWickPrimitives
    (actualFirstVariableS L m X cutF a readX) ActualCountableColorPath.one
    (actualFirstColorP X cutF a readX)
    (actualFirstVariableH L m hL Ustar cutC η K a readC)
    (actualFirstVariableKT L m hL X Ustar cutF cutC η K a readX readC z) z
end FirstVariablePhysical""")
# Direct free particle/hole path functions. No fixed4 symbol survives.
for name,syms in [("actualFreeParticleEndBank","actualFirstVariableCellEp"),("actualFreeHoleEndBank","actualFirstVariableCellEh")]:
    s=take("ActualOccupiedSharpOpenPathBank432",name)
    s=s.replace("(W L:ℕ)(hW:0<W)","(L m:ℕ)")
    s=s.replace(name,name.replace("actual","actualFirstVariable",1))
    s=s.replace("actualCellParticleEndSymbol W L hW hL",syms+" L m hL").replace("actualCellHoleEndSymbol W L hW hL",syms+" L m hL")
    emit(s)
emit("""section FirstVariableSharp
variable (L m:ℕ)(hL:0<L)(X Vstar:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (readX readVs:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)
def actualFirstVariableSharpWickDistinctP1 (z:ℂ):ActualPhysicalWickPrimitiveBank N M Read:=
  let raw:=actualFirstVariableWickRaw L m hL X Ustar cutF cutC η K a readX readC z
  let flat:=actualFirstVariableWickRaw L m hL (fun _=>1) (fun _=>1)
    cutF cutC η K a readX readC 0
  let ep:=actualGroupedEndDifference raw.Ep flat.Ep (fun _ _=>Equiv.refl _)
    (fun i=>actualSmoothRoot L i.1) X readX a
  let eh:=actualGroupedEndDifference raw.Eh flat.Eh (fun _ _=>Equiv.refl _)
    Prod.fst X readX a
  let P1:=actualFirstColorP Vstar cutF a readVs
  {raw with P:=P1, Pc:=ActualCountableColorPath.one.add (P1.scale (-1)),
    Ep:=(actualFirstVariableFreeParticleEndBank L m hL X cutF readX a).add ep,
    Eh:=(actualFirstVariableFreeHoleEndBank L m hL X cutF readX a).add eh}
end FirstVariableSharp""")
head="""import ActualFirstHeldSameXDistinctP1432
import ActualFirstHeldGraphLogFamilies432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.OriginalOccupiedBandBilinearPole851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix MeasureTheory
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read:Type}
"""
print(head+"\n\n".join(parts)+"\nend Step17Source.Occupied.Marked\n")
```

Check all generated declarations in one new module `ActualFirstVariableSameXBank432.lean`. The script prints only source; actual stored input still bound using corrected same-X held pair, as below. A source-only lexical port rather than claims that existing old declarations are compiled. Potential old import missing ActualOccupiedRegularDualColumnSymbol432 still handled by root's pinned closure; no new dependency beyond existing path tree. Type annotations can be made explicit on actualFirstVariableCellK/T/Ep/Eh and KT/resolvent if implicit dimension cannot be inferred.

## 3. Exact held binding and per-label hCost

Keep ActualFirstHeldPhysicalCoordinates.repairedSameX as literal actual UfineStar→Q_h independent Vstar, X raw compatible clipped column, Us actual coarse. Same centered FINEMAP/COARSEMAP and source read maps of old firstWickSameXDistinctP1. Replace definition body with
```lean
  let pair:=A.repairedSameX L cutF U gf gc CF CC fitF fitC aF aC d0 χ forest z
  actualFirstVariableSharpWickDistinctP1 L m hL
    (actualCenteredFineField N L cutF (actualNativeFieldToPaper N cutF pair.Vcolumn))
    (actualCenteredFineField N L cutF (actualNativeFieldToPaper N cutF pair.Vstar))
    (actualCenteredCoarseField M cutC (actualNativeFieldToPaper M cutC pair.Ustar))
    (actualCenteredFineCut N L cutF) (actualCenteredCoarseCut M cutC) η K a
    (readX ∘ actualCenteredFineRead N L cutF)
    (readVs ∘ actualCenteredFineRead N L cutF)
    (readC ∘ actualCenteredCoarseRead M cutC) wave
```
Actual graph/contour held copies use same pair(z), same X and Us, m fixed. Graph calls actualFirstVariableGraph with Gout; contour calls actualFirstVariableContour. Flat contour same m, both fields identity, wave=0. Existing actualPhysicalHeldFamily alpha proof refl of path shape/lift/read/weight for z and z0 now still exact, if held repair negative reads are the fixed complete branch read labels (not branch-outcome-specific lists). Existing actualPhysicalContourScalarFiniteBank resolves one compressed row, not #spin/color multiple. Reuse actualHeldScalarSum for actual Gout-independent stationary Iout/compensation roots. The finite selected graph key is the actual endpoint pair, chosen path subtype clocked by true label, scalar key is Σ i, (contour.bank 0).Path i i from that same bank. Costs on structural live (not final signed W live):
  graph: h² |(actualFirstVariableGraph ...).coeff i j p c d| weight p;
  log: |actualRootLogPathDifference contour flat ... i p| (contour.bank 0).weight i i p.
These are exactly actualLocalPostWickPrice roles, no closed log repeated scalar or old full graph reexpansion. On any protected admitted branch, use original small same-field curved path bound with actual L,m and all colour-grouped flat-relative coefficients. For the direct variable finite S key, numerical abs coefficient per full spin endpoint and color entry ≤ L^{3/2}/(24 L^{4m}) by SU2 adjoint orthogonal, AP modulus1, exact same displacement support and length ≤2m(L−1) (four axes); weight≤exp(2a m(L−1)). This is fixed orientation/path per-label bound and gives total forward row/column price with actual coarse root divisor L^4 by uniform residue for m≥1, not an additional L^4 per path. Output H/KT/contour require full absolute guarded bound for actual outgoing band/corrector (including ratio/owner and long path tails), not implied by the new definitions or S key bound. All original exact no-hole first weak-grade/profile and same correlated tag/used covariance preserved. No full Hreg, native trust or score.


## 4. IMPORTANT exact parser-safe offset correction

In the generation recipe replace the line `fun i=>∑j:Fin m,((d j i).val:ℤ)-m*(((L-1)/2:ℕ):ℤ)` by the explicitly centered per-box sum
```lean
  fun i=>∑j:Fin m, (((d j i).val:ℤ)-(((L-1)/2:ℕ):ℤ))
```
This avoids binder-scope ambiguity (otherwise a parser might subtract m times the center INSIDE each summand). In particular m=4 should be verified against the mathematical original, not blindly equated with the old source that used similarly ambiguous syntax. Every actual variable S route, flat alias cell weight and lifted bank uses this identical corrected offset. The bound 2m(L−1) for four axes uses odd L. The general actual source still requires odd chosen L and exact width N=L*M; these are physical schedule constraints not encoded by hL alone.

## 5. Actual finite variable-column absolute row/column source (not compressed ends)

At physical schedule N=LM (odd L, m≥1), for fixed fine row x, output site y exists exactly when x+d ≡ (L−1)/2 mod L in every axis. Quotients modulo N reduce to residues modulo L because L|N. Given the remaining m−1 offset boxes, this condition determines the first box uniquely in Fin L per axis. That gives exactly L^{4(m−1)} legal tuple choices before 24 coordinate orders; for each choice the actual y is unique in the coarse torus (multiplication by L embeds Z_M→Z_N, centered translation). For fixed output coarse column y, every one of L^{4m} tuples fixes unique x=Ly+(L−1)/2−d modulo N, including windings. One spin index only, and actual adjoint 3×3 is real orthogonal, so summing remaining endpoint colors costs ≤√3 by Euclidean Cauchy. AP has absolute1 and the maximum true MID route length is 2m(L−1). At weight e^{aℓ}, actual S† therefore has scalar-entrywise row hit ≤√3 L^{-5/2} e^{2am(L−1)}, column hit ≤√3 L^{3/2} e^{2am(L−1)}. The adjoint S reverses those. As matrix on actual slots, Schur bound ≤√3 L^{-1/2} e^{2am(L−1)} (without color entry abs, the color-block operator norm gives no √3). At ±wave multiply both by |exp(z/2)|≤e^{|z|/2}, one time. Complete true physical path read support contains all underlying hard constituent links, and any additional protector/repair/tag queries charged in original cover. This raw column estimate does NOT already price the compressed Ep/Eh CL^-3/2. Those require the actual direct free end Fourier estimate and grouped paired difference on selected same-X bank. 

A native exact count can use a finite equivalence: tuple (d:Fin(m+1)→Fin4→Fin L) satisfying the above residue ↔ tail (Fin m→Fin4→Fin L), inverse `Fin.cases` with head coordinates defined by Euclidean nonnegative remainder of the unique prescribed residue minus centered tail sum plus center. Forward tail is `fun j=>d j.succ`. Left/right inverses use Fin.ext and residue equality in Fin L, and `Fintype.card_fun` computes the exact L^{4m}. This concrete injection/surjection preserves all 24 coordinate order IDs, no independent stochastic path choice; numerical cancellations do not enter count. Native syntax not replayed.


Author independent narrow mathematical acceptance of §§1–4, especially explicit per-digit centered offset scope and actual m not fixed4. §5 direct entrywise source estimate remains source-level pending native replay/peer. Existing fixed4 syntax is being checked separately. No full variable-m guarded numerical bank, Hreg or score credit.
