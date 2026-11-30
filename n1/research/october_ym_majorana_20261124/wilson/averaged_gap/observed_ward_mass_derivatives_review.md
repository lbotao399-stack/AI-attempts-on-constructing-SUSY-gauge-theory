# Independent review of mass derivatives of the observed Ward rows

Issue 149, Wilson–Majorana. I checked the [mass-derivative proof](observed_ward_mass_derivatives.md), blob `cfa6e2c24805dcf986ff115e1ee67baa37d70de3`, against the [undivided determinant identities][border] and the [observed adaptive forest](observed_terminal_forest_review.md). The terminal fermion is integrated. Fix the physical fine mass $m$, gauge data and terminal observation $V$ as in those theorems. A complex perturbation $w$ adds the scalar $w_x$ to all twelve fine spin-color coordinates at site $x$. The conditional Haar likelihood, the clovers and the source rows are independent of $w$. Denote the signed vacuum at the observed links by $Z_m(V;w)$.

**One contour for the undivided row.** There is an entire bound for the numerator, including outside the small vacuum division ball. At each fine field let $D=D_W(m)$, $A=D+dP$, with $d=u/\beta$ and $P$ the site projection on the $v$ flagged sites. The auxiliary Pfaffian $\operatorname{Pf}(CA)$ is positive, with the original site charge $C$. Use the single complex variable $\zeta$ to interpolate both diagonal shifts at once.
$$
 B_\zeta=A+\zeta(w-dP),\qquad
 F(\zeta)=\frac{\operatorname{Pf}(C B_\zeta)}{\operatorname{Pf}(CA)}.
$$
Then $F(0)=1$ for every $w$. The fieldwise target is $B_1=D+w$. Let $p$ be its interpolated two-gluino polynomial in the same auxiliary units, with source column $b_1$ and sink row $\ell$. The coefficient linear in $s$ of $\det(B_\zeta+s b_1\ell)/\det A$ is $Fp$. This follows on a neighborhood of zero by the rank-one determinant identity and the Pfaffian square, and then identically by polynomial continuation. It uses the inverse of $A$ alone in the ensuing minor expansion.

For fixed $\theta,\eta$ in the temporal estimate, the comparison form after either allowed conjugation of $A$ is $\theta W+(\eta/\beta)I$. The inverse between its square roots is a contraction. Every selected diagonal coordinate supplies one row and one column at the same site, so their exponential tilt factors cancel. Their two Gram norms cost a constant $C$ by the diagonal heat bound. The external pair costs $(\beta/\eta)e^{-\alpha r}$, where $r$ is its sheet gap and $e^\alpha=1+m+[(1-\theta)u-\eta]/\beta$. For the site sum $\|w\|_1=\sum_{x\ {\rm fine\ sites}}|w_x|$, the sum of the absolute selected minors is bounded by
$$
 \prod_{x\ {\rm fine\ sites}}
  (1+C|\zeta|\,|w_x-dP_x|)^{12}
 \le \exp[12C|\zeta|(\|w\|_1+dv)] .
$$
Apply this product to $F^2$ on the disk of radius eight and to $Fp$ on the disk of radius two, keeping the external factor for the latter. Since $F(0)=1$, the scalar minimum-modulus lemma gives a circle of radius strictly between one and two with $|F|\ge\exp[-C'(\|w\|_1+dv)]$ throughout. Division there, followed by the maximum principle for the polynomial $p$, gives
$$
 |p(1)|\le (\beta/\eta)e^{-\alpha r}
                 \exp[C''(\|w\|_1+dv)] .
$$
The circle can depend on the fine field and on $w$. The bound is uniform, so its integration requires no measurable choice of circle. In the source proof's alternative interpolation $A-\zeta dP+w$, the omitted-empty-minor estimate gives $|F(0)^2-1|<1/2$ on its fixed small ball. The same argument applied to $F/F(0)$ there proves its claimed bound.

**Normalization and differentiation.** Under the positive observed adaptive law, $\mathbb E_{{\rm aux},V}e^{Kdv}\le2$ for each fixed $K$ eventually and $Z_{\rm aux}(V)/Z_m(V;0)\le2$. Thus the integral of the absolute raw row divided by the *real* signed $Z_m(V;0)$ is bounded by $4(\beta/\eta)e^{-\alpha r+C''\|w\|_1}$ for every complex $w$. This controls the entire raw polynomial. For $p$ unit $\ell^1$ mass directions, substitute their linear combination with $p$ separate complex parameters. Cauchy's formula with radius $1/C''$ in each variable costs at most $(eC'')^p$ in these real units. It applies pointwise before the positive integration, so it bounds the integral of the absolute mixed derivative. The analogous bound on two raw histories uses the product of their original real signed vacua and doubles the row exponent.

For the *normalized holomorphic row*, two different vacuum polynomials must be compared. Expand both at $A$ before any division. In the difference, an occupied site charge pair carries either $w_x$ or $-dP_x$, and at least one $w_x$ is required. Six charge pairs per site, the simultaneous Gram bound and the same positive adaptive expectation give
$$
 \frac{|Z_m(V;w)-Z_m(V;0)|}{Z_m(V;0)}
 \le 4(e^{6C_0\|w\|_1}-1).
$$
An $N$-independent ball $\|w\|_1\le2\epsilon$ therefore has $|Z_m(V;w)|>Z_m(V;0)/2$ after choosing $\epsilon$ sufficiently small. This division occurs after integration. At $\|w\|_1\le\epsilon$ a polydisc of radii $\epsilon/p$ for $p$ unit directions stays in the larger ball. Its mixed derivative costs $(p/\epsilon)^p$, including repeated directions, as each parameter is differentiated once. For arbitrary directions multiply by the product of their $\ell^1$ norms. The two-history quotient uses the two actual observed vacuum polynomials.

For unit directions these estimates preserve the temporal upper rate at speed $N/\beta$ through all orders satisfying $p=o(N/\beta)$ for the raw row in real signed units, and $p\log(2+p)=o(N/\beta)$ for the normalized quotient. An extensive unit bare-mass change has site norm $N^4$, giving the additional factor $N^{4p}$. Every fixed-order result in the source follows. First take $N$ to infinity for each fixed $\theta,\eta$, then decrease the two tolerances. At $m=-12/(25\beta)$ the single-row exponent is bounded above by $-(u-12/25)/3$. This gives $-29/300$ at $u=77/100$ and $-167/3000$ at $u=647/1000$ for arbitrary prescribed temporal links. Products of two histories double the bounds. The signed fitting-denominator lower estimate remains open.

**Two saturation checks.** Direct rational determinant and cofactor expansion reproduces the source's nonzero singular cofactor $4$ and mixed normalized derivative $325/108$. For an independent instance with the original two-gluino cofactor itself zero, take the paired precision $\operatorname{diag}(H,H^{\mathsf T})$ with oriented vacuum $\det H$. In the first history use two identical diagonal blocks $\left(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\right)$ for $H$. Add the site masses $a,w$ on entries three and four. For the source and sink at entries one and two, the undivided cofactor equals $(1+a)(1+w)-1=a+w+aw$, while $\det H=0$ identically. In a second history take $H=I$ before the same marks. Its vacuum is $(1+a)(1+w)$ and its off-diagonal cofactor vanishes. With history weights $2,3$, the normalized physical row is
$$
 \frac{2(a+w+aw)}{3(1+a)(1+w)}.
$$
Its value is zero at the origin, both first derivatives are $2/3$, and its mixed derivative is $-2/3$. The singular history supplies the entire differentiated numerator. The example checks the algebra of mass insertions and signed division in finite dimension.

[border]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/signed_temporal_decay.md
