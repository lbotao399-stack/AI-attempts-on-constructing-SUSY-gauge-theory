# Four-dimensional angular rigidity at the twice-subtracted quadratic UV borderline

D06 Issue #300 / PR #303 input f68250a16e3adcbc2f9ba18bfa95418d8f7a7f66. Human Renko6626; native Astra fresh_scope_audit plus root; distinct proof_audit independent math reviewer. No Codex. Completes the remaining **conditional analytic** m=4 obstruction of [qiu_d4_angular_audit.md](qiu_d4_angular_audit.md), inspired by Qiu arXiv:2611.35889v1 §4. This is not an actual SYM kernel theorem.

## Theorem

Let C:R⁴\{0}→R continuous, invariant under signed permutations. For each η>0 assume |C(p)|≤C_η(1+|p|²)(1+log(2+|p|))^r for |p|≥η with fixed finite r≥0. For every axial normal and every diagonal normal (e_i−e_j)/√2, each real transverse k, assume S(Z)=C(√Z n+k), Z>0, has positive twice-subtracted spectral representation
```
S(Z)=a+b(Z−1)+(Z−1)^2∫_0^∞ ξ(ds)/[(Z+s)(1+s)^2],
ξ≥0, ∫ξ(ds)/(1+s)^3<∞,
```
with real a,b (not assumed nonnegative). Then C is radial off p=0. No pointwise positivity of C, no assumed coefficient spectral disintegration.

By the prior independently audited two-chart complex-angle argument, every coordinate pair plane restriction with fixed others equals A+B cos4θ (real reflection eliminates sine); nonzero spectator can tend to zero at nonzero p, yielding this for all pair planes. We supply the remaining elimination at UV borderline γ=2.

## 1. Exact radial-shell polynomial classification

Fix total P=p²>0; squared coordinates x_i=p_i², x_i>0 and Σx_i=P. Along a pair transfer x_i+x_j=t fixed, cos4θ=1−8x_ix_j/t², so shell function affine in pair product v=x_ix_j. In independent coordinates x1,x2,x3 (x4=P−sum), each separate dependence is at most quadratic via pair with x4. On each interior open rectangular box tensor Lagrange interpolation in three coordinates with three nodes each gives a polynomial, no derivative premise. Connected open simplex covered by overlapping boxes; their polynomials agree on open overlap, hence one polynomial. Extend as polynomial in four variables (ignore x4 initially) and symmetrize over S4; restriction unchanged. Fundamental symmetric polynomial theorem gives polynomial Φ_P(e2,e3,e4), with elementary symmetrics e_j and e1=P.

For one pair with spectator squared coordinates y,z, e2,e3,e4 change linearly with v in direction (1,y+z,yz), as e2=v+t(y+z)+yz, e3=v(y+z)+t yz, e4=v yz. Since along this line Φ affine, H=Hess Φ at any distinct positive tuple gives polynomial Q(s,t')=(1,s,t')^T H (1,s,t') of degree≤2 vanishing at six points (x_i+x_j,x_ix_j) for all unordered spectator pairs. For each fixed i, three distinct points on t'=x_i s−x_i² are zeros, so Q restricted to that line identically zero. Q divisible by all four distinct linear factors; degree2 forces Q zero. Thus H=0 at every distinct tuple. Nonzero Vandermonde for elementary symmetric map with e1 fixed yields open e2,e3,e4 image of distinct tuples; polynomial Hess entries vanish identically. Therefore on full shell by continuity,
```
C(p)=c0(P)+c2(P)e2(p²)+c3(P)e3(p²)+c4(P)e4(p²).    (B1)
```
Coefficients defined at each P with no prior differentiability or analyticity.

## 2. Recover holomorphic coefficients and their signed spectral boundary measures

For axial e1 with transverse squared values y=(y2,y3,y4), T=Σy, set F_y(P)=C(√(P−T)e1+k_y) on P>T. Then
F_y(P)=c0(P)+Σ_{j=2}^4 c_j(P)[e_j(y)+(P−T)e_{j−1}(y)].
Each F_y positive twice-subtracted line holomorphic on C\(-∞,T]. Recover c0=F_0. For t>0 and y=(t,0,0), divide F_y−c0 by t(P−t) to recover c2. For y=(t,t,0) subtract c0 and c2 e2, divide by t²(P−2t) to recover c3. For y=(t,t,t) similarly divide by t³(P−3t) after lower terms. These are holomorphic on C\(-∞,3t] (all lower denominators excluded), coincide with (B1) for P>3t, and glue for t↓0 by identity on connected overlaps. Thus all c_j holomorphic C\(-∞,0], real on positive P by conjugation.

Every F_y(P), axial or diagonal with real transverse k (T=|k|²), is a shifted twice-subtracted transform with positive measure ν_y in u=T−s≤T. Rebase at P0>T:
```
F_y(P)=a_y+b_y(P−P0)+(P−P0)^2∫ ν_y(du)/[(P−u)(P0−u)^2].
```
Locally finite ν_y, ∫(1+|u|)^−3ν_y(du)<∞; rebase follows algebra, same spectral measure. Boundary distribution −π^-1 Im F_y(P+i0)=ν_y: on compact interval separate compact-near finite measure Cauchy transform from holomorphic real far tail (integrable by subtractions). The ratio (P−P0)^2/(P0−u)^2 equals one at P=u. Real boundary exists as PV distribution (and real analytic terms), imaginary is measure including atoms. Multiplication by real rational/polynomial factors analytic near segment gives imaginary boundary R(P)ν_y: imaginary factor O(Im P) times distributionally bounded real boundary vanishes, no derivative atoms. Fixed t>0 triangular formulas have denominators nonzero near any compact real segment P≤0, including P=0, so each c_j has imaginary boundary signed Radon measure μ_j there by recursion. Uniqueness on overlapping segments; tests crossing 0 include atoms. On positive P holomorphic reality gives zero boundary, including threshold T for coefficient expressions. For any axial or diagonal line, (B1) extended analytically gives its boundary ν=μ0+Σ e_j(P,k) μ_j; weights real polynomials in P (diagonal squared normal and real transverse, symmetric pair product polynomial). No assumption of spectral densities, atomlessness or common measure made.

## 3. Eliminate all anisotropic spectral measures

Choose arbitrary compactly supported nonnegative smooth test φ on P-line in neighborhood of finite P≤0 (positive side contributes zero). Each line boundary ν≥0 so test-weight integral nonnegative. Use transverse large scale L→∞. Highest coefficient:
- axial y=(L,L,L): e4=(P−3L)L³ ~ −3L⁴ uniformly P compact;
- diagonal n=(e1−e2)/√2, transverse component v(e1+e2)/√2 with v²=L and remaining squared coords L,L: x1+x2=P−2L, x1x2=(P−4L)²/4, e4=(P−4L)²L²/4~+4L⁴.
Divide by L⁴, lower e_j=O(L^j), locally finite measures, dominated compact coefficient limits; opposite inequalities imply μ4(φ)=0, hence μ4=0.

With μ4=0, axial y=(L,L,0) e3=(P−2L)L²~−2L³; diagonal v²=L,y3=L,y4=0 gives e3=L(P−3L)²/4~+9L³/4. Same division yields μ3=0.

Finally axial y=(L,0,0) e2=(P−L)L~−L²; diagonal v²=L and no remaining spectator gives e2=(P−2L)²/4~+L². Thus μ2=0. All statements on signed Radon measures, including atom0, no pointwise residue inference.

## 4. Remove remaining entire/contact pieces

For each fixed axial y, on P≤0 its boundary spectral measure equals μ0. On positive P≤T, (B1) coefficients are holomorphic real from smaller t, so F_y continues across and has no spectral mass there, including threshold. Thus full shifted spectral measures of F_y and c0 coincide. Rebase both at common P0>T; difference exactly affine in P. For y=(t,0,0), t(P−t)c2(P) is affine, vanishes at P=t since c2 analytic there, hence c2 constant. For y=(t,t,0), subtract c2 e2 (affine in P at fixed y), then t²(P−2t)c3 affine and vanishes at P=2t, so c3 constant. Repeat c4 constant. UV on a fixed positive radial direction x_i/P>0 gives e_j~const P^j with positive coefficients, while both C and c0=axis C are O(P log^r P). Highest nonzero constant c_j for j≥2 would dominate; descending all constants zero. Therefore C(p)=c0(p²), radial, as claimed.

## Scope and novelty

This resolves the prior conditional γ=2 log borderline within positive twice-subtracted axial+diagonal line hypothesis, NOT actual D06. Actual Wilson periodic signed scalar diagonal RP at finite spacing is not automatic (see diagonal_open_scalar_obstruction.md), continuum approximate diagonal positivity and physical signed/common hierarchy spectral representation remain to prove; no susceptibility-normalized inference, no frequency-zero distribution ambiguity or contact terms beyond explicit regular C, no higher source arities or spinors. Do not generalize to larger UV degrees/more subtractions; proof relies on first possible quarter-turn harmonic and quadratic growth. Independent proof_audit verified shell polynomial, measure extraction including atom, positivity sign and affine conclusion. Finite algebra helpers and exact controls supplement written analysis; not complete analytic theorem formalized.

