# Mass derivatives of the physical Ward rows at fixed October output

Issue 149, Wilson–Majorana B08. Use the [observed physical forest estimate](observed_terminal_forest_review.md) with terminal fermions integrated. At fixed fine stiffness $\beta$, fixed link pins, fixed terminal gauge field $V$ and fixed bare mass $m$, add a complex scalar mass $w_x$ on each fine site $x$. Its size is $\|w\|_1=\sum_{x\ {\rm fine\ sites}}|w_x|$. The Wilson gauge weight, October kernels, clovers and prescribed data are held fixed during differentiation. Write $Z_m(V;w)$ for the original observed physical vacuum. The real signed density $Z_m(V;0)$ is positive in the stated window.

Fix $0\le b<u$ with $-b/\beta\le m\le1/2592$. Here $u=77/100$ is available with the fine links integrated or finitely many clover sheets fixed. For a prescribed complete fine temporal field and the optional clover sheets take $u=647/1000$. Use a compatible cube of side $N$ and cumulative October ratio $L$ with $L/\beta^{1/4}\to\infty$, $\beta/\log N$ tending to a finite positive limit. We prove that a fixed complex site-mass ball about $m$ is free of observed vacuum zeros, and that fixed-order normalized derivatives of both fitted products retain their full real-mass upper decay rates.

**Complex vacuum division.** Write $D=D_W(m)$, $d=u/\beta$ and $P$ for the projection onto the fine sites of flagged Neumann boxes, with $v$ their total number. The adaptive matrix $A=D+dP$ has positive charge Pfaffian $\operatorname{Pf}(CA)$ with the physical charge $C$. At fixed real $m$ consider the original physical vacuum polynomial at $D+w$ divided by this adaptive Pfaffian. Expand about $A$ in the site charge pairs of $w-dP$. To subtract the value at $w=0$, retain just the monomials containing at least one $w_x$. Each on-site pair costs at most a fixed $C_0$ by the original diagonal heat estimate and the Gram bound on every mixed Pfaffian. There are six charge pairs per site. The resulting absolute difference is bounded by
$$
 \frac{|\operatorname{Pf}(C(D+w))-\operatorname{Pf}(CD)|}{\operatorname{Pf}(CA)}
 \le e^{6C_0dv}(e^{6C_0\|w\|_1}-1).
$$
Indeed one may expand separate factors for $w_x$ and the adaptive removal in the same pair, bounding a simultaneous use by its nonnegative majorant although the Grassmann monomial vanishes. Under the positive adaptive probability tilted by the original observed likelihood, $\mathbb E_{{\rm aux},V}e^{Kdv}\le2$ eventually for each fixed $K$, and $Z_{\rm aux}(V)/Z_m(V;0)\le2$. Consequently
$$
 \left|\frac{Z_m(V;w)}{Z_m(V;0)}-1\right|
 \le4(e^{6C_0\|w\|_1}-1).
 \tag{1}
$$
Take $\epsilon>0$ small enough that $4(e^{12C_0\epsilon}-1)<1/2$. This proves $|Z_m(V;w)|>Z_m(V;0)/2$ for $\|w\|_1\le2\epsilon$ at every output and all allowed pins. The expansion is polynomial even at an original Pfaffian zero.

**Complex insertions in the bordered determinant.** Fix $0<\theta<1-b/u$ and $0<\eta<(1-\theta)u-b$. The temporal conjugation in the [physical cofactor proof][border] has $\alpha=\log(1+m+[(1-\theta)u-\eta]/\beta)$. It gives a contraction for the tilted $A^{-1}$ between square roots of $\theta W+(\eta/\beta)I$, where $W$ is the covariant Wilson half-Laplacian. Each internal spin-color site coordinate costs at most $C_1$ per row-column pair. The external unit gluino rows on time sheets at separation $r$ cost $(\beta/\eta)e^{-\alpha r}$. Keep this original real $A$ for the expansion.

At fixed gauge field put $A_z=A-zdP+w$ and $F(z)=\operatorname{Pf}(CA_z)/\operatorname{Pf}(CA)$. For source column $b_1$ and sink row $\ell$, let $p(z)=F(z)\ell A_z^{-1}b_1$ with its polynomial extension. The coefficient linear in $s$ of $\det(A_z+s b_1\ell)/\det A$ is $F(z)p(z)$. Its principal-minor expansion about $A$ uses the diagonal update $w_x-zd\mathbf1_{\{x\ {\rm flagged}\}}$ on each of the twelve spin-color coordinates per site. Every internal coordinate occurs once on the row and once on the column side. Its opposite temporal weights cancel exactly, also on the sites carrying both marks. The determinant Gram bound yields
$$
 \begin{aligned}
 \max_{|z|\le2}|F(z)p(z)|
 &\le (\beta/\eta)e^{-\alpha r}\exp[12C_1(\|w\|_1+2dv)],\\
 \max_{|z|\le8}|F(z)|^2
 &\le\exp[12C_1(\|w\|_1+8dv)],\\
 |F(0)^2-1|&\le e^{12C_1\|w\|_1}-1.
 \end{aligned}
$$
The last estimate omits the empty subset in the unbordered determinant. Decrease $\epsilon$ so $e^{24C_1\epsilon}-1<1/2$. Then $|F(0)|\ge 1/\sqrt2$ throughout the ball. The scalar minimum-modulus lemma of [the physical cofactor proof][border] applies to $F(z)/F(0)$ at radii one and two, with outer radius eight and log upper bound $C(1+dv)$. On a circle $1<|z|<2$ centered at zero it gives $|F(z)|\ge e^{-C'(1+dv)}$. Divide the bordered bound on that circle and apply the maximum principle to $p$ inside. At $z=1$ this proves
$$
 |p(1)|\le C_{\theta,\eta}\,\beta\, e^{-\alpha r+C_{\theta,\eta}dv}
 \qquad (\|w\|_1\le2\epsilon).
 \tag{2}
$$
This costs no loss in the coefficient of $r$. At an arbitrary point of the mass ball the marked physical numerator is the polynomial $p(1)$ times the real adaptive vacuum, irrespective of singularities of $D+w$.

**Physical derivatives.** Integrate (2) against the observed adaptive probability and divide by the physical complex vacuum using (1). The source and sink spin norms cost at most $96$ for the averaged source and summed sink and an additional $N^{3/2}$ for a prescribed point source. The physical sink shifts have $r=t,t-1,t+1$ at $t=N/3$. Thus every normalized original Ward row, as a holomorphic function of $w$, is bounded on $\|w\|_1\le2\epsilon$ by $C_{\theta,\eta}N^{3/2}\beta e^{-\alpha(t-1)}$. For an averaged source the factor $N^{3/2}$ is omitted. The two-history bound is the product of the two such bounds times two for the two ordered terms. Its physical normalization is $Z_m(V_1;w)Z_m(V_2;w)$, with the respective original pins. Bounded joint gauge observations independent of $w$ are allowed by the same absolute integral.

At $\|w\|_1\le\epsilon$ take nonzero directions $w_1,\ldots,w_p$ for $p\ge1$. Cauchy's formula on the polydisc of radii $\epsilon/(p\|w_j\|_1)$ bounds the mixed derivative by the corresponding preceding bound times
$$
 (p/\epsilon)^p\prod_{j\ {\rm mass\ directions}}\|w_j\|_1
 \le p!(e/\epsilon)^p\prod_{j\ {\rm mass\ directions}}\|w_j\|_1.
$$
A zero direction gives zero. A uniform bare mass direction has norm $N^4$; the positive radius in a *uniform* complex bare mass is therefore $2\epsilon/N^4$. For the derivative at zero take the large-$N$ limit before sending $\theta,\eta$ to zero. Each fixed number of uniform derivatives costs a polynomial in $N$ and leaves the upper row and fitted-product rates unchanged. The same conclusion holds for varying orders $p=p_N$ whenever $p_N\log(N+p_N)=o(N/\beta)$. At $m=-12/(25\beta)$ the one-row and two-history upper rates at speed $N/\beta$ are $-29/300,-29/150$ with free fine links and $-167/3000,-167/1500$ at every prescribed fine temporal field. These estimates concern derivatives of the signed normalized rows or products. An absolute-value function need not be differentiable at a zero. A lower bound for the signed fitting determinant and the relative signs at the two mass endpoints remain open.

**Finite mass and normalization check.** Take the paired precision $\operatorname{diag}(B,B^{\mathsf T})$ with standard off-diagonal skew charge, oriented so the vacuum is $\det B$. For the three sites and two site-mass marks $a,w$, take
$$
 B=\begin{pmatrix}3+a&-2&-1\\-1&3-z+w&-1\\-1&-2&3\end{pmatrix}.
$$
Direct determinant expansion gives $\det B=8-8z+8w+a(7-3z+3w)$ and $\operatorname{adj}(B)_{31}=5-z+w$. At $z=1$ and $a=w=0$ the vacuum vanishes and this cofactor equals four. Weighting the two histories $z=1,0$ by $2,3$ respectively gives $Z=24+29a+40w+15aw$ and marked numerator $23+5w$. At the origin the normalized mixed derivative is $\partial_a\partial_w[(23+5w)/Z]=325/108$. The physical partition is nonzero throughout $|a|+|w|\le1/8$, since $|Z-24|\le5+15/256<12$ there.

[border]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/signed_temporal_decay.md
