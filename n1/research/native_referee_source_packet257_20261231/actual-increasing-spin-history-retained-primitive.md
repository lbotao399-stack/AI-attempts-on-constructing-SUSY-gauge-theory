# Correct actual increasing-spin history for the retained physical primitive bank (not fixed four-box surrogate)

31 Dec 07:48 UTC. Original Spin history overlap_order_spin_dec26 (actual blob74bd292… read /tmp/cold2-spin-history.md) §1(1)–(4): m_s=J_s−1, J_s≥6, 0≤J_{s+1}−J_s≤1, actual chosen ratios L powers3. Existing d01-target-native/ActualOccupiedSmoothAuxiliaryColumn432, ActualOccupiedRegularBandSymbolAndPath432, ActualOccupiedCountableBandPhysicalBank432, ActualOccupiedFreeCellCompressionSymbol432, ActualOccupiedOrdinaryPhysicalNeumann432 and ActualOccupiedSharpOpenPathBank432 are genuine FIXED-4 smooth comparison producers, but not the actual increasing physical selected history. Their formulas assume uniform cumulative h_M^4, while original explicitly warns using same m on both input/output cumulative bands would mismatch joints. Do not instantiate actual retained high coefficient source with these fixed-4 numerics. Replace only the physical primitive column/band/free cell corrector with the actual chosen history below, retaining the existing countable grouped paths, CAR, owner graph, local conditional law, actual stationary Gin. The special first compound acts on a bare MID spin field with fixed chosen L0,m_*; hard2 gauge doubling is not a spin width2. Start spin history bare at MID, append that one fixed smooth column then actual ordinary scheduled columns. No new physical law, no changed Z, no heavy native replay.

## 1. Actual cumulative filter, exact centered alias reindex

Use a chronological fine→coarse list of actual (L,m), first chosen special (L0,m_*), then ordinary factors; m is actual J−1 for the ordinary stages. For an existing history h of width W>0 and actual filter B_h(q), extending by (L,m) gives W'=L W and B_{h'}(q)=B_h(q)·h_L(W q)^m. Bare W=1,B=1. Thus B_h=H_{s,N} of literal Spin history(1); no arbitrary filter input. Pole vector v_h(p)=W^-1 Σ_{r centered width W} B_h(q_r)^2 sin q_r/(ω(q_r)+k(q_r)), q_r=(p+2πr)/W. For real p the square is absolute square since the centered h_L is real; for complex p the analytic continuation is the product h_L(p)h_L(−p)=h_L(p)^2, not absolute square. For odd L, centered h_L finite Fourier sum is periodic. On punctured real torus, define p_l=(p+2πℓ)/L, and reindex full centered alias by r_full=ℓ+L r' with ℓ∈centered L, r'∈centered W. Equivalently natural indexes r_nat=l_nat+L r'_nat in Fin(LW), since (L−1)/2+L(W−1)/2=(LW−1)/2. Exact bijection independently per axis by Euclidean div/mod. Then q_full=(p_l+2πr')/W and W q_full=p_l+2πr'; h_L periodic. Thus the graph vector identity v_{h'}(p)=L^-1 Σ_ℓ h_L(p_l)^{2m} v_h(p_l), exact physical Spin history(2). Its matrix graph version gives precisely the S-column alias amplitude L^-1/2 h_L^m for the same actual input/output occupied projections. Special prefix finite, no κ spin or hard gauge factor. Exact independent integer check 1560 centered alias cases for L=3,9,27, W=1,3,9,27 PASS (fractions; no floating point).

Pole removal is the same original Bands(5) with actual history B: D=W²(ω(p/W)+k(p/W)), d=W sin(p/W), A=B_h(p/W)^2, u=nonprincipal full filter sum, W0=ω−k. Then denominator H=D(1+u·u)+2A d·u+A²W0, num=D u+A d. Exact d·d=D W0; involution K_h=Γ[(2D/H−1)I+2iγ·num/H], projection (1+K_h)/2. At p=0 all h_L(0)=1, A=1,D=d=0,H=2,u finite, so K_h(0)=−Γ and P_-; no 0/0. Uniform strip analytic source is actual Spin history Proposition with inherited monotone m_t and first fixed prefix, not Bands fixed4 alone. In increasing physical fine depth m_t nondecreasing, equivalently chronological fine→coarse history nonincreasing by≤1 away fixed prefix. Formula (3) and (4) pay extra filter factors by geometric ∑(m_t−m_{t−1})/M ≤1/2; first prefix finite chosen constants retained. All curved path row estimates use original actual current J_s and neighbor data selected before L_s, not uniform across arbitrary histories. True joint alias identity above is indispensable to compression floor and free end bounds.

## 2. Native direct variable-m spin history and finite smooth physical column

Source candidate using exact existing HistMomentum/histBox/histAliasMomentum and original denominator/numerator, actual author Paper.gamma/gammaFive. An inductive history prevents supplying an unrelated numerical filter. Selected data provide actual odd width, m and J; do not infer analytic strip solely from inductive object. No replay.
~~~lean
import ActualOccupiedSharpOpenPathBank432

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.OriginalOccupiedBandBilinearPole851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix MeasureTheory
open scoped BigOperators Matrix

inductive ActualIncreasingSpinHistory where
  | bare
  | extend (prior : ActualIncreasingSpinHistory) (L m : ℕ) (hL : 0<L)

def ActualIncreasingSpinHistory.width : ActualIncreasingSpinHistory→ℕ
  | .bare=>1
  | .extend h L _ _=>L*h.width

theorem ActualIncreasingSpinHistory.width_pos (h:ActualIncreasingSpinHistory):0<h.width:=by
  induction h with
  | bare=>decide
  | extend h L m hL ih=>exact Nat.mul_pos hL ih

def ActualIncreasingSpinHistory.filter : ActualIncreasingSpinHistory→HistMomentum→ℂ
  | .bare,_=>1
  | .extend h L m hL,q=>
    h.filter q*(histBox L (fun μ=>(h.width:ℂ)*q μ))^m

def actualIncreasingNonprincipal (h:ActualIncreasingSpinHistory)(p:HistMomentum):Fin 4→ℂ:=fun i=>
  ∑r∈Finset.univ.erase (histPrincipalAlias h.width h.width_pos),
    let q:=histAliasMomentum h.width p r
    (h.width:ℂ)⁻¹*(h.filter q)^2*Complex.sin (q i)/(actualBandOmega q+actualBandK q)

def actualIncreasingPrincipalA (h:ActualIncreasingSpinHistory)(p:HistMomentum):ℂ:=
  (h.filter (histScale h.width p))^2

def actualIncreasingH (h:ActualIncreasingSpinHistory)(p:HistMomentum):ℂ:=
  denominator (actualBandD h.width p) (actualIncreasingPrincipalA h p) (actualBandW h.width p)
    (actualIncreasingNonprincipal h p) (actualBandd h.width p)

def actualIncreasingNum (h:ActualIncreasingSpinHistory)(p:HistMomentum):Fin 4→ℂ:=
  numerator (actualBandD h.width p) (actualIncreasingPrincipalA h p)
    (actualIncreasingNonprincipal h p) (actualBandd h.width p)

def actualIncreasingBandSymbol (h:ActualIncreasingSpinHistory)(p:HistMomentum):Matrix (Fin 4) (Fin 4) ℂ:=
  let f:=actualBandD h.width p/actualIncreasingH h p
  let u:=fun i=>actualIncreasingNum h p i/actualIncreasingH h p
  Paper.gammaFive*((2*f-1) • (1:Matrix (Fin 4) (Fin 4) ℂ)+
     (2*Complex.I) • ∑i,u i • Paper.gamma i)

def actualIncreasingBandProjection (h:ActualIncreasingSpinHistory)(p:HistMomentum):Matrix (Fin 4) (Fin 4) ℂ:=
  (1/2:ℂ) • (1+actualIncreasingBandSymbol h p)

def actualIncreasingSpinFourier (h:ActualIncreasingSpinHistory)(d:LiftVector)(α β:Fin 4):ℂ:=
  ((1/(2*Real.pi)^4:ℝ):ℂ)*
    ∫p in physicalMomentumBox,Complex.exp (-Complex.I*(dotLift p d:ℂ))*
      actualIncreasingBandSymbol h (fun μ=>(p μ:ℂ)) α β

abbrev ActualIncreasingOffset (L m:ℕ):=Fin m→Fin 4→Fin L
abbrev ActualIncreasingPath (L m:ℕ):=ActualIncreasingOffset L m × Equiv.Perm (Fin 4)

def actualIncreasingOffset (L m:ℕ)(d:ActualIncreasingOffset L m):LiftVector:=
  fun i=>∑a:Fin m,(((d a i).val:ℤ)-(((L-1)/2:ℕ):ℤ))

def actualIncreasingRoute (L m:ℕ)(p:ActualIncreasingPath L m):List Step:=
  actualOccupiedOrderedRoute (actualIncreasingOffset L m p.1) p.2

def actualIncreasingColumnScalar (L m:ℕ):ℂ:=
  ((((L:ℝ)*Real.sqrt L:ℝ):ℂ))/((L:ℂ)^(4*m)*24)

variable {N M:ℕ+}{Read:Type}

def actualIncreasingSmoothColorS (L m:ℕ)(Vcol:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite M) Read where
  Path _ _:=ActualIncreasingPath L m
  coeff x y p:=
    let route:=actualIncreasingRoute L m p
    if actualOccupiedPaperRouteEnd x.1 route=actualSmoothRoot L y.1 ∧ x.2=y.2 then
      (actualIncreasingColumnScalar L m*actualOccupiedPaperAP cut x.1 route) •
        Paper.adjoint (actualOccupiedPaperTransport Vcol x.1 route)
    else 0
  lift _ _ p:=fun i=>(stride:ℤ)*actualIncreasingOffset L m p.1 i
  reads x _ p:=(actualOccupiedPaperReadList x.1 (actualIncreasingRoute L m p)).flatMap readMap
  weight _ _ p:=Real.exp (a*stride*(actualIncreasingRoute L m p).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le
end Step17Source.Occupied.Marked
~~~
Exact path orientation matches earlier actualSmoothColorColumnBank (S† rows fine, cols coarse), centered Paper atlas root L*y+(L−1)/2 and actual translated AP cut; this differs from original U01 native old position root L*y by the known atlas translation. First hard compound may use actual MID links from Q_h and stride/readMap doubled physical fine links, not change m or Fourier width. For retained ordinary stride1. Variable m includes m=4 fixed prior as special case, exact same path count and scalar then. Do not sum displacement probability after gauge transport in a different order.

## 3. True variable-history cell Gram and direct free end primitive, no fixed W surrogate

Replace existing fixed4 actualCellFineBand/actualCellSmoothColumn/actualCellCompressionGram only as follows. Same cell types ActualCellSpin, ActualCellCompression and centered residue. In fine band choose actual history h, output uses h.extend L m hL. True S† cell symbol is sum over EXACT same m-box displacement choices, phase exp(i p·(r+d)/L) on divisible live term, normalized L^{3/2} L^{-4m}; color order average at flat identity cancels /24 by 24 occurrences. No new alias factor. For complex p opposite transpose uses −p, not conjugated wave. The actual regular Gram Z(p)=AF(p)P_h(p) AF(−p)^T+AG(p)(1−P_{h'}(p))AG(−p)^T. On selected positive cap/gap, use (Z−ζ)^−1 and at ζ=0 actual common K/T, Ep/Eh, emitted graph/scalar as existing; same exact P_h and P_h' needed at both. Source continuation:
~~~lean
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable (h:ActualIncreasingSpinHistory)(L m:ℕ)(hL:0<L)(p:HistMomentum)

def actualIncreasingCellP:Matrix (ActualCellSpin L) (ActualCellSpin L) ℂ:=
  fun a b=>(∑l:HistAlias L,
    let q:=histAliasMomentum L p l
    Complex.exp (Complex.I*∑i,q i*
      ((actualCellCentered L a.1 i-actualCellCentered L b.1 i:ℤ):ℂ))*
    actualIncreasingBandProjection h q a.2 b.2)/(L:ℂ)^4

def actualIncreasingCellH:Matrix (Fin 4) (Fin 4) ℂ:=
  actualIncreasingBandProjection (.extend h L m hL) p

def actualIncreasingCellSdag (L m:ℕ)(p:HistMomentum):Matrix (ActualCellSpin L) (Fin 4) ℂ:=
  fun a b=>if a.2=b then
    ((((L:ℝ)*Real.sqrt L:ℝ):ℂ))/(L:ℂ)^(4*m)*
    ∑d:ActualIncreasingOffset L m,
      if ∀i:Fin 4,(L:ℤ) ∣ actualCellCentered L a.1 i+actualIncreasingOffset L m d i
      then Complex.exp (Complex.I*∑i,p i*
        (((actualCellCentered L a.1 i+actualIncreasingOffset L m d i)/(L:ℤ):ℤ):ℂ))
      else 0
    else 0

def actualIncreasingCellAF (L m:ℕ)(p:HistMomentum):Matrix (ActualCellCompression L) (ActualCellSpin L) ℂ:=
  fun a b=>match a with
  | .inl f=>if f.val=b then 1 else 0
  | .inr g=>actualIncreasingCellSdag L m (-p) b g.val

def actualIncreasingCellAG (L m:ℕ)(p:HistMomentum):Matrix (ActualCellCompression L) (Fin 4) ℂ:=
  fun a b=>match a with
  | .inl f=>actualIncreasingCellSdag L m p f.val b
  | .inr g=>if g.val=b then 1 else 0

def actualIncreasingCellGram:Matrix (ActualCellCompression L) (ActualCellCompression L) ℂ:=
  actualIncreasingCellAF L m p * actualIncreasingCellP h L p * (actualIncreasingCellAF L m (-p))ᵀ+
  actualIncreasingCellAG L m p*(1-actualIncreasingCellH h L m hL p)*(actualIncreasingCellAG L m (-p))ᵀ

def actualIncreasingCellResolvent (ζ:ℂ):Matrix (ActualCellCompression L) (ActualCellCompression L) ℂ:=
  (actualIncreasingCellGram h L m hL p-ζ • 1)⁻¹

def actualIncreasingCellK:Matrix (ActualCellSpin L) (ActualCellCompression L) ℂ:=
  actualIncreasingCellP h L p*(actualIncreasingCellAF L m (-p))ᵀ*
    actualIncreasingCellResolvent h L m hL p 0

def actualIncreasingCellT:Matrix (Fin 4) (ActualCellCompression L) ℂ:=
  (1-actualIncreasingCellH h L m hL p)*(actualIncreasingCellAG L m (-p))ᵀ*
    actualIncreasingCellResolvent h L m hL p 0

def actualIncreasingCellEp:Matrix (Fin 4) (ActualCellSpin L) ℂ:=
  actualIncreasingCellT h L m hL p*actualIncreasingCellAF L m p

def actualIncreasingCellEh:Matrix (ActualCellSpin L) (Fin 4) ℂ:=
  actualIncreasingCellK h L m hL p*actualIncreasingCellAG L m p*actualIncreasingCellH h L m hL p
end
end Step17Source.Occupied.Marked
~~~
Syntax note Lean omits unused section variables: actualIncreasingCellP arguments h,L,p (not m,hL), as used. If real cast syntax differs spell explicitly. For the analytic row transpose at -p, actual band symbol has direct old adjoint reality as original real strip; no conjugating complex p. Existing actualFreeEndFourier can consume (actualIncreasingCellEp h L m hL) and Eh, and actualSpinCompressionCorrectorBank's coefficient replaced by actualFreeEndFourier on actualIncreasingCellResolvent h L m hL (fun p=> ... ζ), same physical path root and signed lift. The grouped subtraction copies the SAME variable-history path shape for raw/flat, not old fixed4 flat; all actual Gin keys retained with coefficients zero on flat. Existing actualBuildPhysicalWickPrimitives consumes resulting common S,P,B,H,KT. Full countable primitive binding §4 follows; original all-depth analytic/absolute series estimates still separate native obligations.


## 4. Complete physical increasing retained band, corrector, common KT, sharp open, graph and contour (lexical port)

This is an exact source-level modification list on existing actual path constructors, not arbitrary supplied matrices. Preserve EVERY unchanged coefficient branch/readMap/lift/weight. In `ActualOccupiedCountableBandPhysicalBank432.lean` definitions actualBandBlockCoeff through actualBandColorProjectionBank, rename prefix actualBandBlock/actualBandColor to actualIncreasingBandBlock/actualIncreasingBandColor. Replace (W:ℕ)(hW:0<W)(kind:ActualOccupiedColumnKind) by (h:ActualIncreasingSpinHistory), W hW kind by h, and each actualOccupiedSpinFourier by actualIncreasingSpinFourier. Retain actualBandCappedDifference, actualBandJoinedRoute, actualBandComparisonRoute, actualBandBinomialCoefficient, exact /24, /24², true spin intermediate, AP only at full joined endpoint, all 3×3 blocks before subtraction; no extra sign on common color route. In particular this defines actualIncreasingBandColorProjectionBank on h by ½(I+A∑binomial E^k), not an independently fitted projection.

In `ActualOccupiedCountableCorrectedCompression432.lean` copy only actualSpinCompressionCorrectorBank as actualIncreasingCompressionCorrectorBank. Replace (W L:ℕ)(hW:0<W)(hL:0<L) by (h:ActualIncreasingSpinHistory)(L m:ℕ)(hL:0<L), and actualCellResolventFourier W L hW hL ζ z by actualFreeEndFourier (fun p=>actualIncreasingCellResolvent h L m hL p ζ) z. Same exact centered source physical root, lift, canonical route, AP, coefficient and supports. The §3 resolvent uses argument p then ζ, check declaration after elaboration; no pole assignment (actual selected spectral contour avoids zero). The finite real primitive Gram uses h and h.extend L m hL.

Then in `ActualOccupiedOrdinaryPhysicalNeumann432.lean` copy actualOrdinaryColorS/P/H/B, CompressionPairedProduct/ResidualBank/ResolventBank/KTBank as actualIncreasingColorS/P/H/B, actualIncreasingCompressionPairedProduct/ResidualBank/ResolventBank/KTBank. Replace section variables W L hW hL by h L m hL, ColorS takes L m and directly calls actualIncreasingSmoothColorS L m, ColorP uses actualIncreasingBandColorProjectionBank h, ColorH uses actualIncreasingBandColorProjectionBank (.extend h L m hL), ColorB unchanged actualColorStationaryC Gin P. Preserve all raw/flat common path keys, including Gin.scale 0, raw original wave and flat wave0. Replace corrector call by actualIncreasingCompressionCorrectorBank h L m hL ζ; actualCompressionGroupedResidual and actualCompressionCountableInverse remain literal. Raw and flat shapes have definally the same keys and lifts, hence shape=Equiv.refl and sameLift=rfl. The actual common K/T uses ζ=0 on precisely the same bank. At initial special compound use true bare Wilson projector source (actualFirstColorP, not the continued .bare band unless proven equal); the selected entering smooth output band is actualIncreasingBandColorProjectionBank (.extend .bare L m hL), and the same variable m S and direct cell symbol must be used in the actual first reference as well. The bare overlap spectral projection equals the no-filter pole formula by original Bands(3) at regular nonzero p; that equality and the compatibility of bare capped representation with the flat Fourier source are separate explicit source checks, not definitional path equality.

From `ActualOccupiedPhysicalWickPrimitiveBank432.lean` copy actualOrdinaryPhysicalWickPrimitives as actualIncreasingPhysicalWickPrimitives with exact actualBuildPhysicalWickPrimitives argument order S B P H KT z. From `ActualOccupiedSharpOpenPathBank432.lean` copy actualFreeParticleEndBank/HoleEndBank as actualIncreasingFreeParticleEndBank/HoleEndBank, parameters h,L,m,hL. Replace actualCellParticleEndSymbol W L hW hL by actualIncreasingCellEp h L m hL (and Eh), actualFreeEndFourier unchanged. Then actualIncreasingSharpPhysicalWickPrimitives is the exact same raw + direct free + grouped raw-minus-flat sharp formula using actualIncreasingPhysicalWickPrimitives twice with identical h,L,m, true Gin.scale0, all three identity link fields and wave0 in flat. Keep Eq(7),(8) actual sharp end estimate on these direct Fourier symbols, NOT a separate absolute sum of flat product KT paths. The exact same raw wave and contour primitive generates graph and scalar paths by `ActualOccupiedPhysicalGraphAndLogBanks432`: copy actualOrdinaryPhysicalGraphBank replacing just actualOrdinaryColorH/S and actualOrdinaryCompressionKTBank by increasing counterparts. Gout.scale0 is the same inherited stationary curvature keys. actualColorGroupedOutputGraph unchanged (coarse quotient lift/L, common transport once). The contour A.bank ζ is actualIncreasingCompressionResolventBank (z,ζ), F.bank ζ the same expression on identity links/zero wave/Gin.scale0. Root trace anchored once at actualCompressionScalarAuthorAnchor, actualRootLogPathDifference exact sign/closed contour; no extra multiplicity or Icomp scalar. All source-only, no replay.

This port corrects the physical increase-order numerical bank while maintaining originally proven finite W/read/composition signatures. Its uniform analytic strip/corrector/row derivative admissibility is the original Spin history Proposition and actual curved §4, not a statement about arbitrary inductive histories. Actual finite truncation is paired path approximation, convergence after full grouping, never finite equality of a partial inverse sum.

## 5. Exact one same Gaussian normalization in physical used coordinates, and ordinary retained raw V

Source `ActualChronologicalPhysicalHeldChart432.actualHeldLocalPrecision w A U y = y⁻¹ • ((actualUsedCoordinateWindow w U).cov A)⁻¹`, actualHeldNativeField, actualHeldCompletion. In original scaled centered Z coordinates, physical link a=mean+g Z, g=(sqrt y)⁻¹. Put C_U=(actualUsedCoordinateWindow w U).cov A, P=C_U⁻¹. Exact quadratic q(y⁻¹ P,Z)=y⁻¹q(P,Z). Thus same pointwise normalized complex density
ρ_{y⁻¹P,β}(Z)=ρ_{P,β/y}(Z).
This is equality of the entire literal original complex partition integrals and their quotients, not just an unnormalized exponential; no new determinant or Haar multiplier. PD C_U and y>0 are actualHeldLocalPrecision_supply. Source-only tiny Lean leaf:
~~~lean
import ActualChronologicalPhysicalHeldChart432
import XuGap.OriginalMarkedJoinedGaussianIntegral944
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.MagneticGrid Matrix MeasureTheory
open scoped Matrix BigOperators
variable {I G R:Type*}[Fintype I][DecidableEq I][DecidableEq G][Fintype R]

theorem actualHeldLocalDensity (w:Windows I G)(A:Rows G R)(U:Finset I)
    (y:ℝ)(β:ℂ)(z:U→ℝ):
    originalJoinedDensity944 (actualHeldLocalPrecision w A U y) β z=
      originalJoinedDensity944 ((actualUsedCoordinateWindow w U).cov A)⁻¹ (β/(y:ℂ)) z := by
  let P:=((actualUsedCoordinateWindow w U).cov A)⁻¹
  have hq (x:U→ℝ) :
      originalRealQuadratic944 (y⁻¹ • P) x=y⁻¹*originalRealQuadratic944 P x := by
    simp [originalRealQuadratic944,Matrix.smul_mulVec_assoc,dotProduct_smul,smul_eq_mul]
  have he (x:U→ℝ) :
      Complex.exp (-β*(originalRealQuadratic944 (y⁻¹ • P) x:ℂ)/2)=
      Complex.exp (-(β/(y:ℂ))*(originalRealQuadratic944 P x:ℂ)/2) := by
    rw [hq]
    push_cast
    congr 1
    rw [div_eq_mul_inv]
    ring
  have hp:originalComplexPartition944 (y⁻¹ • P) β=
      originalComplexPartition944 P (β/(y:ℂ)) := by
    unfold originalComplexPartition944
    simp_rw [he]
  change Complex.exp (-β*(originalRealQuadratic944 (y⁻¹ • P) z:ℂ)/2)/
    originalComplexPartition944 (y⁻¹ • P) β=
    Complex.exp (-(β/(y:ℂ))*(originalRealQuadratic944 P z:ℂ)/2)/
      originalComplexPartition944 P (β/(y:ℂ))
  rw [he,hp]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHeldLocalDensity
~~~
Actual y>0 ensures the quotient well-defined via actual original complex partition nonzero; identity algebra itself totalized. Check simp lemma names during replay, no heavy compiler required here.

Ordinary retained counterpart of actualFirstHeldPhysicalCoordinates: copy its structure, rename ActualOrdinaryHeldPhysicalCoordinates, replace every (N*2).val by N.val, cut:Paper.Lattice N, rawFine as actualNativeFieldToPaper N A.cut (A.rawNative z); remove rawMID entirely. Q_source unchanged, no physical hard doubling or independent MID law. Its repaired function is literally actualHeldNativeRepairPair L (A.rawNative z) U gf gc CF CC (fitF z) fitC aF aC d0 χ forest with original physical fine/coarse reference cells; returns Vs/Us/Vf/Vcolumn, two distinct clip fields. Its increasingWick function uses the same actualCenteredFineField N L A.cut on pair.Vf and pair.Vcolumn, actualCenteredCoarseField M cutC on pair.Ustar, same actualCenteredFineCut/CoarseCut, same readF/readColumn/readC reindex, actualIncreasingSharpPhysicalWickPrimitives h L m hL and actual prior stationary Gin. All measured raw curvature/spin scalar alternatives read A.rawFine z BEFORE repair. Local link depends only on actual full active color coordinates in used U (actualHeldNativeField_used). Whole chart covariance is computed before restricting U; different eligible term component U values use principal marginal only after every scalar/graph/mark/repair read is included. For fixed joint probe G/h use one complete used union per decorated selected term, including all old E/K, comparison, complete graph and contour keys and all source subsets; A0 baseline is the same chart with omitted mark operations (not omitted scalar evidence). No global fictitious independent union normalizer across incompatible selected charts.
