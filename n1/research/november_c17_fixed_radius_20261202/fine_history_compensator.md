# Source-inclusive compensator for a centered ratio-nine comparator

Scope: frozen Wilson–Majorana regulator, main 2bc49aaff6fcbe8e9540c05a3938772989327073; use the pointwise ordered-product history in #157, with stochastic W5 discussed only as a further conditional program. This supplement to PR #290 supplies a complete source identity and explicit quantitative local comparison. It is not a replacement gauge kernel, not uniform in RG depth, not a result at a selected physical mass, and not a score request.

## 1. Exact fine-history identity

Fix actual fine and intermediate gauge fields and a common lifted spin frame. Let Q_H=Q_2 Q_1 be the literal pair of centered normalized spatial averages, and Q_D the centered direct all-shortest ratio-nine spatial average. Both have coefficient 1/81 per original endpoint before transport. In the physical W2 parameters, A_H=Q_H/3 and A_D=Q_D/3 are the complete means, and c_H=I/3+Q_2 Q_2^T/9. The direct contact I/9 is mismatched even flat. Add a normalized independent Gaussian with contact I/3 to match the flat contact c*=4I/9. For full left retained odd tags ξ and original fine field λ multiply the resulting direct generating polynomial by
\[
 {\cal C}(\xi,\lambda;U_0,U_1)=
 \exp\{\xi^T\Delta A\,\lambda-\xi^T\Delta c\,C^{-1}\xi/2\},\quad
 \Delta A=A_H-A_D,\quad \Delta c=c_H-c^*I .
\]
The even source exponents commute. Multiplication gives exactly the hierarchical generating polynomial, coefficient by coefficient, before removing λ. All incoming marks and their contacts can be included as spectators when multiplying and integrating, and \({\cal C}(0,\lambda)=1\). No inverse of the fine operator, division by a physical Pfaffian, or change of orientation is needed. The fine-field dependence is essential: the single changed edge in #290 yields coefficient \(\sin\theta/486\) on an originally erased direction, which is first order in plaquette chord and nonzero at arbitrarily small curvature. Thus no retained-only or generally curvature-quadratic correction on *all* sources can replace this identity.

## 2. Real compact site/path bounds

Let δ be the supremum adjoint fine plaquette chord in one final cell; let η be the maximum operator difference of its actual oriented intermediate links from straight ordered three-link fine transports, in a common frame at the intermediate roots. Include the same relative spin signs in both. Pinned #157 has η=0 by its definition, not by a theorem for stochastic W5. Let δ₁ be the actual intermediate adjoint plaquette chord in that cell. Write an endpoint y=3u+v with u,v in {-1,0,1}⁴, p=|supp u|, q=|supp v|, and k=|supp u∩supp v|. Compare a hierarchical and a direct path by sorting both to a uniformly random shared axis order while retaining the order of letters on any one axis, then canceling signed backtracks. Each axis coordinate remains between 0, 3u_i, and y_i; hence the whole homotopy is inside the final centered cell. Operations take place on the lattice cover, so the thermal signs agree after reduction. Every orthogonal elementary swap costs δ for real unitary transport.

Twice the expected total swap count for that y is
\[
S_2(y)=9\binom p2+\binom q2+3(pq-k)+\sum_{i<j}|y_i||y_j|.
\]
Indeed, any ordered pair of unequal axes in a word must change order with probability 1/2 under the independent common ordering. Hierarchical word lengths in its two pieces on each participating axis are 3 and 1, whereas the direct word has |y_i| letters on axis i. Thus the total expectation is at most 96. Replacing the actual intermediate links by their straight fine predictor in the hierarchical path costs at most pη. Coefficientwise, \(\|(\Delta A)_{Xy}\|\le(96\delta+4\eta)/243\). There are 6561 disjoint fine endpoints in each final cell, \(\sum_y S_2(y)^2=45124224\), and \(\sum_y p^2=8(6561)\), so the stronger row ℓ² operator estimate is
\[
 \|(\Delta A)_X\|_{\ell^2\to\ell^2}\le(42\delta+2\sqrt2\,\eta)/3 .
\]
Disjoint cells give the same global spectral bound. Weighted column and row sums get at most an \(e^{16\kappa}\) factor in the fine distance weight \(e^{\kappa d(X,y)}\). Declare the full macrocell the support of each correction; no neighboring cell or gauge-dependent distant site is needed.

For each of the 81 intermediate offsets with p active axes, let \(\bar O\) be the average of its p! shortest-path rotations. The exact variance identity \(I-\bar O\bar O^T=\frac12{\mathbb E}(O-O')(O-O')^T\) compares independent paths. Their relative Kendall inversion distance has second moment 0,0,1/2,19/6,67/6 for p=0,1,2,3,4, respectively. Weighted by the offset multiplicities 1,8,24,32,16, the mean square is 292/81. Thus
\[
 0\le -\Delta c,\qquad
 \|\Delta c_X\|\le(146/729)\delta_1^2 .
\]
In #157 each intermediate plaquette fills a 3-by-3 rectangle of original plaquettes, so δ₁≤9δ and the physical estimates are \(14\delta\) and \(146\delta^2/9\), respectively. In stochastic W5 the deterministic replacement of intermediate fields remains forbidden. At any real stochastic history there is instead the local comparison \(\delta_1\le 9\delta+4\eta\) when δ includes the four straight-predictor links' fine rectangle.

For the exterior decomposition norm built from ℓ² row norms and volume norms of decomposable wedges, submultiplicativity follows from the wedge volume inequality. At fine and retained row radii \(r_\lambda,r_\xi\), the one-cell exponent costs \(12 r_\xi r_\lambda \|(\Delta A)_X\|+6r_\xi^2\|\Delta c_X\|\), using 12 retained coordinates and unitary charge normalization. Hence the norm of \({\cal C}_X-1\) is at most the exponential of this cost minus one. For a fixed support of retained tags only those cells appear; source-free words get no price. This is not a uniform budget summing \(\xi\) at fixed positive radius over indefinitely many sites. For the absolute monomial norm used by W5, rather than the decomposable norm, the same cell-local polynomial is bounded with an explicit fixed factor per block by conversion \(\|v\|_{\ell^1}\le\sqrt{\dim}\|v\|_{\ell^2}\); no depth-uniform norm equivalence is asserted.

## 3. Ordered local complex jets for literal #157

Use ordered Lie increments on oriented original fine adjoint links, maximum summed increment norm s, so each oriented complex link and its inverse have norm at most \(B=e^s\). The fine plaquette chord is bounded by \(\delta_z\le\delta+e^{4s}-1\) by telescoping the four factors. A signed swap modifies a product by a single local four-link defect, costing at most \(B^{16}\delta_z\) for the at-most-16-link path. The analytic transpose identity persists, since complex adjoint transport is complex orthogonal. The two intermediate paths in the contact comparison have lengths at most 12 in fine links, with up to nine elementary swaps per crossed pair of intermediate axes. Thus the norms for the same polynomial exponent are
\[
 \|(\Delta A(z))_X\|\le14B^{16}\delta_z,\qquad
 \|\Delta c(z)_X\|\le(146/9)B^{24}\delta_z^2 .
\]
Apply the coefficient Cauchy estimate on the chosen polydisc, with the radii of the *specified ordered increments*, to obtain its ordered derivatives. This does not preserve bare δ-smallness under differentiation or assert a complex chart for moving stochastic references.

## 4. Actual stochastic history

The fixed-background identity works before integrating the genuine tagged October law, with its literal physical mean factors and matrix contacts. A positive-contact interpolation on the same tagged history is available algebraically, but bounding its differentiated connected weights on that law and uniform iteration are separate work. See [the separately reviewed W5 graft](tagged_two_block_graft.md) for a conditional fixed-depth comparison on the unchanged stochastic law.

## 5. Why this is not the large-odd donor estimate

The pinned November chiral source at 986dd35e0c0c930b90b0cd5886fb066ff7126be0, `YM/CF/Vp929/Ledger/Economy.lean:64–94`, explicitly buys \(L^{-4}<\mathrm{VolumeRate.propagation}\), an independent scale-small inequality proportional to \(L^{-2}\), the threshold \(N_2>4\,Cu\), and `reach_fit` on the same patch (as well as upstream `Vale.score`). `Year.lean:78` transports this threshold into `rate_ledger_0`; `YM/SU5/FiniteGaugeData/LocalLimit/Election/Ledger.lean:54–60,103–129` chooses a sufficiently large *odd* patch and macro \(R.L^b\). No claim that these hold at 3 or 9 follows. The local exact compensator removes the pointwise dictionary obstruction, but neither its bound nor W5 fixed-depth comparison pays the actual linked signed gauge drift, scale-uniform error or the donor's evolution law. No score change.

Replay with `node replay_source_compensator.js`: it checks all 6,561 endpoints, integer interpolation contacts, averaged Kendall squares, and six rational one-edge linear obstructions. The complex estimates are analytic, not Lean or a gauge-integration verification.


## Current-stop coefficient pressure for the exact flat free Wilson–Majorana output

**Scope.** Analytic, fixed-lattice statement uniform in ratio-three depth and current volume. No score or changed criterion. Main input 2bc49aaff6fcbe8e9540c05a3938772989327073. The free construction uses AP temporal and periodic spatial boundary conditions, deterministic identity links at all carried stops, complete unmarked retained Grassmann density, original fermion kernel, and the exact original partition denominator. The final section gives a separate positive-mass interacting comparison and a signed reduction, without asserting the physical critical trajectory.

### 1. Source pins and convention

- [Literal composed Wilson–Majorana kernel, PR #157 at dcca26f87e9dd50114da3be53f0aa06591ec14cc, formulas (1), (4)–(7), (13)–(14)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md). The block's *full physical field* is integrated in (14); never set it to zero as a denominator shortcut. At identity links the actual hierarchical and centered spatial averages coincide, but the hierarchical contact is c_L=(1−L^-1)I/2, not 1/L.
- [W2 Majorana reality and C convention, main (1)–(7)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2bc49aaff6fcbe8e9540c05a3938772989327073/n1/research/october_route_20261125/w2_fermion_block/body_soul/reality_and_complete_sources.md); [C10 normalized contact and radius algebra, main (4), (8), (10)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2bc49aaff6fcbe8e9540c05a3938772989327073/n1/research/stage35_followup_20261124/kernel_normalization/exact_reference_transport.md).
- [W5 free-reference bridge](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2bc49aaff6fcbe8e9540c05a3938772989327073/n1/research/october_route_20261125/w5_soul_step/review/free_reference_bridge.md) supplies flat Dirac-symbol locality and convergence; the present estimate is instead an exterior norm of the exact normalized **full density**, controlled even while the inverse has a shrinking thermal gap. [November donor Reservoir/Norm.lean L15–25](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L15-L25) defines its integrated Stated bound, used with a separately supported test and Healing. This is a Stated-type coefficient estimate, not a transfer of those other hypotheses.

Let r>0; an odd linear form f^Tχ has cost r||f||₂ with complex Euclidean row norm. For each Grassmann degree take the infimum over decompositions into decomposable wedges of sums of products of row costs; then sum the degrees. Denote this projective exterior norm by |·|_r. It is unitarily invariant, submultiplicative, and does not use a coordinate ℓ¹ bound for a long row. Normalize oriented Berezin integration on W2's C with |Pf C|=1, so changes of unitary basis cost only a modulus-one orientation factor.

### 2. Exact norm of the normalized Gaussian polynomial

For a skew covariance G on 2d coordinates, the unique normalized Gaussian **density polynomial against oriented Berezin** is the exterior dual of the Wick moment functional with source covariance G. This works even if G is singular, since top pairing of the finite exterior algebra is nondegenerate and its moments are Pfaffian minors. Writing σ_1,...,σ_d≥0 for the skew-Takagi pair singular values of G, the norm is exactly

    |W_G|_r = ∏_{j=1}^d (σ_j+r²).                                      (1)

To prove this, use unitary congruence G=U (⊕_j σ_j J₂) U^T. In the pair coordinates W_G is, up to modulus-one orientation and fixed pair ordering, ∏_j(σ_j+χ_(2j−1)χ_(2j)). The displayed product is an upper bound by submultiplicativity. For the lower bound sum the coefficients indexed by unions of full canonical pairs in each even degree. For a decomposable wedge with row matrix F this functional equals Pf(F J F^T), with J=⊕J₂. If F has full row rank write F=H R with H=(F F^*)^1/2 and R coisometric. Then |Pf(F J F^T)|≤det H≤∏||f_i||₂ since ||R J R^T||≤1. Rank defect gives zero. This functional is therefore bounded by the unweighted projective norm, and it attains the desired lower bound on each homogeneous part of the positive pair product. This includes zero singular values; no matrix inverse is used in (1).

For density relative to the common normalized contact γ₀ of covariance C⁻¹/2, multiply W_G by the inverse of the contact's density polynomial. In a canonical pair this inverse is 2(1−2χ₁χ₂), after the choice of orientation for that pair, with norm 2(1+2r²). Thus the following bound requires no conditioning on nonzero pinned vacuum:

    |dG/dγ₀|_r ≤ [2(1+2r²)]^d ∏_{j=1}^d(σ_j(G)+r²).                     (2)

### 3. Flat AP physical full output at every stop

Let L=3^s and let n=(n₁,n₂,n₃,n_t) be the current lattice side lengths, each ≥1, with fine side lengths L n. Let V_s=∏ n_i. The free fine Dirac symbol in the project's Wilson normalization is

    D_W(m,q)=m+∑_ν(1−cos q_ν)+i∑_ν γ_ν sin q_ν,

where γ_ν are Hermitian Euclidean Clifford matrices. The exact squared singular value is (m+∑(1−cos q_ν))²+∑ sin²q_ν on all spin/color modes. In the entire real interval m≥−1/2, put x=|q|_∞∈(0,π]. If x≤π/2 use |sin x|≥2x/π. If x≥π/2 use m+∑(1−cos q_ν)≥(1−cos x)/2 and sqrt((1−cos x)²/4+sin²x)≥sin(x/2)≥x/π. Therefore

    ||D_W(m,q)^−1|| ≤ π / |q|_∞.                                      (3)

The fine AP momenta exclude q=0, so the fine oriented Pfaffian at identity links is nonzero throughout this interval and positive by its continuation from positive large mass. Equation (3) does not assert a uniform pointwise gap.

The flat centered raw Q_L has coordinate weights L^−2. Its downsampled Fourier alias amplitude, with orthonormal site Fourier bases, is

    f_L(q)=L^−4 ∑_(x∈[-(L−1)/2,(L−1)/2]^4) exp(iq·x).

At each retained coarse momentum p, aliases are the L^4 representatives q=(p+2πℓ)/L in the principal fine zone, with ℓ taken modulo L in each coordinate. The same statement holds at the AP seam: p_t=(2k+1)π/n_t modulo 2π and a fine alias has q_t=(2k+1+2 n_t ℓ_t)π/(L n_t). Seam signs in the literal block give this signed Fourier periodization. Orthogonality of the L-th roots of unity in the length-L centered interval gives

    ∑_(q alias p) |f_L(q)|² = 1,        |p|_∞≤L |q|_∞.                  (4)

For the first identity, in one coordinate expand |f_L|², sum out the alias root phase, and observe that the only endpoint difference divisible by L in this interval is zero. The second uses the representative of smallest modulus modulo 2π. All four dimensions are products.

Use the exact original physical denominator before taking a norm: conditioning on this fixed free background, normalization of the kernel means that the **full retained output divided by the original partition** is Gaussian with block covariance G_s=H_s C_c^-1. Its Dirac-side Fourier symbol is

    H_s(p) = c_L I + L^−1∑_(q alias p) |f_L(q)|² D_W(m,q)^−1,
    c_L=(1−L^−1)/2.                                                   (5)

Formula (5) follows by integrating the original normalized repeated Gaussian kernel on the full fields, or by convolving its linear source generating function, and does not substitute the pinned Schur scalar. From (3)–(4),

    ||H_s(p)|| ≤ 1/2 + π/|p|_∞ ≤ 1/2 + π/|p_t|,                       (6)

including s=0. The spin C_c^-1 is unitary; the singular values of the full G_s are those of the twelve-by-twelve blocks H_s(p), by unitary Fourier diagonalization of H_s (the skew covariance's congruence pairs p and −p, which does not change its singular values). Each skew-Takagi pair is counted twice in the full singular spectrum.

For the AP frequencies, the average satisfies exactly

    (1/n_t) Σ_(p_t) log(π/|p_t|) ≤ ∫_0^1 −log u du = 1.               (7)

Indeed the absolute AP representatives divided by π are the midpoints (2j−1)/n_t repeated twice, for 1≤j≤floor(n_t/2), plus the point 1 if n_t is odd. The midpoint rule for convex −log u underestimates its integral on intervals of length 2/n_t. The remaining odd interval has nonnegative integral and point value zero in the sum. The integrable logarithmic pole at u=0 is permitted. Since π/|p_t|≥1, (6) implies

    log(r²+||H_s(p)||) ≤ log(r²+3/2)+log(π/|p_t|).

Combining (1), (6), (7) thus gives fresh current-stop bounds

    |W_(G_s)|_r ≤ [e(r²+3/2)]^(6 V_s),
    |dG_s/dγ₀|_r ≤ [2e(1+2r²)(r²+3/2)]^(6 V_s).                     (8)

For r=2 these bases are 11e/2 and 99e, respectively. There is no e^(C V_fine), no log L, and no positive fixed spectral floor; arbitrary compatible AP aspect ratios and stop depths are permitted. This statement is solely for the identity-holonomy free trajectory; flat torons shifting the AP momenta may have near-zero or zero modes and are not silently included. No support, reflection, or interacting RG conclusion is drawn.

### 4. Exact compact gauge-history disintegration: positive-mass comparison and signed target

This section restores the actual positive normalized gauge kernels and all carried link histories; it is a separate statement. For real m≥−1/2 define the unnormalized **signed physical gauge-history measure** by the original fine Wilson gauge factor, the original oriented fermion Pfaffian P(h)=Pf(C D_W(m;U₀))/Pf(C), and the actual normalized transition kernels. Do not replace it by a positive pinned Pfaffian law. The analytic bare Pfaffian in U₀ is not identically zero by (3) and the identity-link AP test, so its zero set has Haar measure zero on the connected full compact gauge manifold. The real analytic zero-set fact also applies if additional weights restrict Haar by a density; the history's fine marginal remains absolutely continuous. Pointwise saturation on the zero set is not discarded from any pointwise source statement.

For a nonzero Pfaffian history, the normalized full retained covariance is

    G_h=(c_h + B_h D_W(m;U₀)^−1 B_h^T) C_c^−1,
    B_h=L^−1/2 Q_s...Q_1,      ||B_h||≤L^−1/2,     0≤c_h≤I/2.         (9)

The Q_j are evaluated on their respective **actual** compact gauge-history inputs; (9) also follows by Gaussian composition and does not identify actual random paths with paths at fixed U₀. Let ν be the positive history law obtained by replacing P by |P| in the exact full history weight and dividing by its integral. Wherever the original AP partition is positive, put S=E_ν sgn(P)>0. The actual normalized endpoint density is the pushforward of signed weight sgn(P)W_(G_h) dν/S, expressed in common oriented coordinates. Integrating its coefficient norm over current endpoint Haar and using triangle inequality gives

    ∫ Haar(dU) |ρ_s^can(U,·)/Z_original|_r
      ≤ [2(1+2r²)]^(6 V_s) / S
              × E_ν ∏_(j=1)^(6V_s) (r²+σ_j(G_h)).                   (10)

This is an exact-law upper bound, not an equality of coefficient norms; compact gauge averaging and the signed physical partition are both retained. No inverse is needed to define the exact full density polynomial; (9) may be used on the full-measure nonsingular set when evaluating the bound. A useful floor-free signed pressure target in the critical regime is to bound the explicit exponential moment in (10) by e^(C V_s) and the average sign from below by e^(−C' V_s) under this **same** |P|-tilted history law. Neither quantity is estimated by conditional pinned positivity alone.

One interacting compact comparison is unconditional, at a running *positive comparison mass*. For m>0 and Lm≥κ>0, accretivity gives ||D_W^-1||≤1/m and original Pfaffian positivity at every gauge field by continuous mass deformation from large m. Hence S=1, (9) implies ||G_h||≤1/2+1/κ at every actual gauge history, and (10) at r=2 gives

    ∫ Haar(dU) |ρ_s^can(U,·)/Z_original|_2
              ≤ [18(9/2+1/κ)]^(6 V_s).                              (11)

The bare comparison mass may vanish as 1/L; this is not the tuned critical Ward mass or a bound on arbitrary multiscale stops below this threshold. Equations (10)–(11) are full unmarked densities, not a statement about independently supported tested source insertions or Healing.

### 5. Runnable exact replay (Node)

This checks the discrete alias orthogonality inputs, the representative inequality on compatible AP samples, a weaker integer version of the AP logarithm bound, and the polynomial pair convention without requiring any trigonometric floating-point evaluation.

~~~javascript
"use strict";
const assert=(b,m)=>{if(!b)throw Error(m)};
const ipow=(x,n)=>x**BigInt(n);
let aliasPairs=0, aliasSamples=0, entropy=0, pairTerms=0;
for(const L of [1,3,9,27,81]){
  const h=(L-1)/2;
  let cnt=0;
  for(let i=-h;i<=h;i++)for(let j=-h;j<=h;j++){
    if((i-j)%L===0){assert(i===j,"character orthogonality");cnt++}
    aliasPairs++;
  }
  assert(cnt===L,"unit downsampling weights");
  for(let n=1;n<=23;n++)for(let k=0;k<n;k++)for(let l=0;l<L;l++){
    // Fine q/pi=(p_n+2n*l)/(nL), with representative in [-1,1).
    const p=2*k+1>=n ? 2*k+1-2*n : 2*k+1;
    let q=p+2*n*l;
    while(q>=n*L)q-=2*n*L;
    while(q< -n*L)q+=2*n*L;
    assert(Math.abs(p)<=Math.abs(q),"principal alias lower");
    assert((q-p)%(2*n)===0,"inverse matching");aliasSamples++;
  }
}
for(let n=1;n<=257;n++){
  let den=1n;
  const d=[];
  for(let k=0;k<n;k++)d.push(Math.min(2*k+1,2*n-2*k-1));
  d.sort((x,y)=>x-y);
  for(let j=1;j<=Math.floor(n/2);j++)assert(d[2*j-2]===2*j-1&&d[2*j-1]===2*j-1,"midpoint multiplicity");
  if(n%2)assert(d[n-1]===n,"odd terminal midpoint");
  for(const k of d)den*=BigInt(k);
  assert(ipow(BigInt(n),n)<=ipow(3n,n)*den,"integer pressure check");
  entropy++;
}
for(let d=0;d<=10;d++){
  const s=Array.from({length:d},(_,j)=>BigInt(j%4)), r2=4n;
  let total=0n;
  for(let m=0;m<(1<<d);m++){
    let t=1n;
    for(let j=0;j<d;j++)t*=m&(1<<j)?r2:s[j];
    total+=t;pairTerms++;
  }
  assert(total===s.reduce((t,a)=>t*(a+r2),1n),"pair norm product including zeros");
}
console.log(JSON.stringify({aliasPairs,aliasSamples,entropy,pairTerms,controls:"all pass"}));
~~~
