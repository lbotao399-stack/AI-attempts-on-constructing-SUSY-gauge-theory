# C15: fixed-history quadratic localization and the mixed-Weyl radical scalar

Keep the actual ternary kernel, both Weyl spaces, original charge frame, and fixed fine gauge history. Let \(P\) project to the retained orthonormal charge pairs, \(\tau=(bc_b)^{-1}\), and \(\alpha=\tau/(1+\tau)=(bs_b)^{-1}\). In the regular sector write \(K=PD^{-1}P-I\) on the retained space. The 12:42 proof showed \(K\) is skew-Hermitian and \(\gamma_5\)-odd, with cross block \(M=P_+D^{-1}P_-\). Set \(F(K)=\frac12\log\det(I+\alpha K)\), the log excess over the fixed noise reference in the positively oriented Pfaffian convention. All the determinants below are strictly positive by the original \(\gamma_5\) symmetry, which is retained under cutting complete charge-pair chiral frames into cells.

## Quadratic localization (same field in every cell)

Decompose the retained space into orthogonal cell subframes respecting the Weyl and charge pairings. Let \(K_0=\operatorname{diag}(K_{aa})\) and \(E=K-K_0\). On \(K_t=K_0+tE\), \(0\le t\le1\), \(R_t=(I+\alpha K_t)^{-1}\) is a contraction because \(K_t\) is skew-Hermitian. Determinant differentiation gives
\[
 F'(K_t)=\tfrac{\alpha}{2}\operatorname{tr}(R_t E),\qquad
 F''(K_t)=-\tfrac{\alpha^2}{2}\operatorname{tr}(R_tER_tE).
\]
The first derivative vanishes at zero because \(R_0\) is block diagonal and \(E\) is block off diagonal. Cauchy–Schwarz in Hilbert–Schmidt norm yields the cutoff-independent coefficient bound
\[
 \left|F(K)-\sum_a F(K_{aa})\right|
 \le \frac{\alpha^2}{4}\|E\|_{\rm HS}^2
 =\frac{\alpha^2}{2}\sum_{a\ne a'}\|M_{a+,a'-}\|_{\rm HS}^2 .
\]
No assumed smallness of cross blocks is needed for this estimate. There is in general no sign of the difference, even for two plus and two minus one-coordinate test directions, and adding charge partner copies does not fix it. A first-order inverse estimate also follows directly from the resolvent identity, \(\|R_1-R_0\|_{\rm HS}\le\alpha\|E\|_{\rm HS}\). On a diagonal cell the linear perturbation cancels: using \(R_1-R_0=-\alpha R_0ER_0+\alpha^2 R_0ER_1ER_0\),
\[
 \|\Pi_a(R_1-R_0)\Pi_a\|_1\le \alpha^2\|\Pi_a E\|_{\rm HS}^2 .
\]
Here the terms with \(R_0\) adjacent to the cell projections preserve the cell, and \(E^\dagger=-E\). The quantity \(R\) is exactly the regular compressed terminal inverse (up to the reference \(1+\tau\)), rather than an inverse of a different cell Dirac operator.

For periodic extents multiples of \(L\), let the frame be resolved into spatial site-labelled pairs (any subset is allowed), and shift a hard cube partition of side \(L\) uniformly over its \(L^d\) origins. For a coarse pair of sites \(x,y\), the cut probability is at most \(\min(1,d_1(x,y)/L)\), where \(d_1\) is periodic lattice distance: use the shorter arc probability in each coordinate then the union bound. Hence
\[
 \mathbb E_{\rm shift}\left|F(K)-\sum_aF(K_{aa})\right|
 \le\frac{\alpha^2}{2}\sum_{x,y}\min(1,d_1(x,y)/L)\|M_{x+,y-}\|_{\rm HS}^2.
\]
All cell compressions are taken *after* evaluating the inverse on the same original gauge field. If integrating regular histories, define \(r(U)\) as the pointwise cross budget and tilt the original vacuum by \(\exp(\sum_a F(K_{aa}))\). The log ratio of the true regular scalar to the cell-reference scalar lies between \(\log\mathbb E_{\rm diag}e^{-r}\) and \(\log\mathbb E_{\rm diag}e^{r}\). This prices the physical defect using the actual law, not products of independently gauge-averaged cell determinants. Boundedness requires the corresponding tilted exponential/tail estimate, not merely an unweighted mean or shift-average. Thus the exact estimate localizes the missing supplier but does not prove it.

## Exact mixed-Weyl singular completion

On a singular field with kernel dimension \(h\), let \(A=P\Pi P\), where \(\Pi\) is the fine kernel projection, \(G\) the orthogonal projection onto \(\ker A\) inside \({\rm ran}\,P\), and \(K=P(D^+-(I-\Pi))P\). At fixed finite field the physical mass regulator has
\[
 PD_m^{-1}P=m^{-1}A+I-A+K+o(1)
\]
in operator norm on \({\rm ran}\,P\). The complementary reduced \(K\) remains skew-Hermitian, gamma-five odd, and charge-compatible. In the determinant after dividing by the regular reference power, decompose \({\rm ran}\,P={\rm ran}\,A\oplus\ker A\). The upper-left inverse is \(O_U(m)\) since \(A\) is strictly positive there, so its Schur correction to the lower block tends to zero. The lower block tends to \(I+\alpha GKG\) on \(\ker A\); the upper block determinant has leading factor \((\alpha/m)^r\det_+A\) with \(r=\operatorname{rank} A\). Multiplying the positive bare Pfaffian asymptotic \(m^{h/2}|p_\perp|\) gives zero if \(r<h\) and otherwise the exact raw normalized scalar
\[
 |p_\perp|\alpha^{h/2}\sqrt{\det_+A}\,
 \exp\!\left[\frac12\log\det\nolimits_{\ker A}(I+\alpha GKG)\right].
\]
For a single chirality \(K=0\), recovering the 12:42 radical Gram formula. In mixed Weyl, compressing to the unsaturated frame is essential: neither the full retained inverse nor a scalar-only radical factor accounts for the surviving nonzero modes. This formula is pointwise and has no substitute gauge measure. It does not furnish native exponential integrability or an extensive/mixed field logarithm and awards no score.

## Exact replay

This integer replay uses synthetic \(2\times2\) real cross blocks \(M=\frac1{16}\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\) at \(\alpha=1\). For a small off-diagonal quadratic budget \(T=(b^2+c^2)/16^2<1\), the theorem implies the rational consequences \(1-T\le\det_{\rm full}/\det_{\rm cells}\le (1-T)^{-1}\) from \(\exp(T)\le (1-T)^{-1}\). It also checks that both determinant difference signs occur. Passed 254,898 exact assertions; counts of strictly negative and positive differences are 17,488 and 109,624.

```js
// BigInt determinant-ratio sanity checks, synthetic mixed frames.
let n=0, less=0, greater=0;
for (let b=-10n;b<=10n;b++) for(let c=-10n;c<=10n;c++)
for(let a=-32n;a<=32n;a+=4n) for(let d=-32n;d<=32n;d+=4n){
 const u=16n**2n, T=b*b+c*c, offdet=a*d-b*c;
 const full=u*u+u*(a*a+b*b+c*c+d*d)+offdet*offdet;
 const cells=(u+a*a)*(u+d*d);
 if(T>=u)throw Error('grid outside certified region');
 if(full*u<cells*(u-T)||full*(u-T)>cells*u)throw Error([a,b,c,d]);
 if(full===cells && !T){}else if(full<cells)less++;else if(full>cells)greater++;
 n++;
}
if(!less||!greater)throw Error('both signs needed');
console.log({checks:2*n,less,greater});
```
