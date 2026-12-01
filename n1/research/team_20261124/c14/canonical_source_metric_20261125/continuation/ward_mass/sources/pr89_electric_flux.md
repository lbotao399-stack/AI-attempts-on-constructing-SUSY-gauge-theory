# Electric flux and temporal plaquettes in the physical Wilson trace

Use the compact four-dimensional $SU(2)$ Wilson–Majorana theory of [the signed magnetic contact, §§1–3](../wilson_signed_magnetic_contact/README.md). The bare coupling is $0<g\le1$, $\beta=4/g^2$, the common period is $N\ge3$, the bare gluino mass is real with $|m|\le1/2592$, and the gluino has the physical antiperiodic temporal seam. Keep the normalized physical trace, including Gauss projection and temporal holonomy. The volume is $V=N^4$.

In the transfer with temporal convolution split symmetrically about the spatial multiplication, measure the electric representation on a single spatial link. Its label $l=0,1,\ldots$ denotes spin $l/2$. The corresponding Peter–Weyl orthogonal projection commutes with both endpoint gauge transformations. Write $Q$ for the resulting thermal probability law of $l$. For the central temporal kernel $w_\beta(U)=\exp[-\beta(1-\operatorname{tr}_{\bf2}U/2)]$ the convolution eigenvalue in this representation and its multiplicity give
$$
 \lambda_l(\beta)=2e^{-\beta}I_{l+1}(\beta)/\beta,\qquad
 p_\beta(l)=(l+1)^2\lambda_l(\beta).
 \tag{1}
$$
Here $I_\nu$ is the modified Bessel function. The character expansion at the identity gives $\sum_{l\,\mathrm{representations}}p_\beta(l)=w_\beta(1)=1$.

**Theorem.** The relative entropy $D_{\rm KL}(Q\Vert p_\beta)$ is bounded independently of $N,g,m$. On every sequence $g\downarrow0$ the physical laws of $(l+1)/\sqrt\beta$ are tight. Every weak limit has bounded relative entropy with respect to the radius of a standard three-dimensional Gaussian vector. In particular the normalized electric flux cannot concentrate at zero. For an elementary temporal plaquette $p$, the oriented spacetime expectation obeys $|\langle 1-\operatorname{tr}_{\bf2}U_p/2\rangle_m|\le C/\beta$. The last quantity is a signed expectation; the electric representation measurement is positive.

## 1. A bounded source for electric representations

Fix a spatial link direction $i$ and a second spatial direction $j$. At every time choose direction-$i$ links whose $j$ coordinate belongs to a cyclic independent set of size $\lfloor N/2\rfloor$. For example take $0,2,\ldots,2(\lfloor N/2\rfloor-1)$. Their density $d=\lfloor N/2\rfloor/N$ is at least $1/3$. Let $\phi$ be any bounded real function of $l$. Modify the direction-$i$ kinetic convolution on these selected links by multiplying its eigenvalues by $e^{\phi(l)}$. In the convolution-centered physical transfer this is a symmetric source insertion with half the exponent on each side, since the label projections commute with the entire kinetic operator. Let $Z_m(\phi)$ denote the trace of the $N$th power of the modified physical transfer. Differentiating $\log Z_m(t\phi)$ at $t=0$ gives $dV\mathbb E_Q\phi$ by translations. Convexity follows from the same Schatten three-lines formula as for [the slice source in §1](../wilson_signed_magnetic_contact/README.md#1-comparing-the-physical-pressure-to-the-pure-gauge-pressure). Thus
$$
 dV\mathbb E_Q\phi\le \log[Z_m(\phi)/Z_m(0)] . \tag{2}
$$

The central kernel on each marked temporal plaquette in the path integral is
$$
 w_{\beta,\phi}(U)=
 \sum_{l\,\mathrm{representations}}(l+1)\lambda_l(\beta)
             e^{\phi(l)}\chi_{l/2}(U),\qquad
 |w_{\beta,\phi}(U)|\le \sum_{l\,\mathrm{representations}}p_\beta(l)e^{\phi(l)} .
 \tag{3}
$$
Here $\chi_{l/2}$ is the character of dimension $l+1$. Equation (1) gives absolute uniform convergence. The Fourier multipliers remain positive. The kernel values may have either sign. To recover the spacetime representation take the spectrally equivalent transfer with the same new convolution in the middle and the original spatial multiplication on both sides. Inserting spatial link configurations at each step restores (3) with the usual gauge projection on the seam. The full Majorana Berezin polynomial is unchanged because the modified kernel acts only on gauge links.

## 2. Removing the marked plaquettes

Write $u_p=1-\operatorname{tr}_{\bf2}U_p/2$. A marked $0i$ plaquette and its translate by $e_j$ are opposite faces of an elementary cube. The latter face is unmarked by construction, and the four lateral faces have orientations $0j$ or $ij$. Parallel transporting all faces to a common base point expresses the marked holonomy as a product of the other five holonomies or their inverses, each conjugated by a unitary. This is the cube boundary identity obtained by cancelling edges around the five-face disk. Since $\|1-U\|_{\rm HS}^2=4(1-\operatorname{tr}_{\bf2}U/2)$, the unitary telescoping identity and Cauchy–Schwarz give $u_p\le5\sum_{q\,\mathrm{other\ faces}}u_q$. Each unmarked face is used by at most two selected cubes: a $0j$ face can be shared in direction $i$, an $ij$ face in direction $0$, and an opposite $0i$ face has a unique predecessor in direction $j$. Consequently
$$
 \sum_{q\,\mathrm{unmarked}}u_q\ \ge\ \tfrac1{11}\sum_{p\,\mathrm{all\ plaquettes}}u_p . \tag{4}
$$
The auxiliary pure-gauge partition with the marked plaquettes removed is therefore bounded by $Z_{\rm g}(\beta/11)$. For each plane orientation rotate the pure transfer so one coordinate of that plane is time. The one-link comparison $\lambda_l(\beta/11)\le11^{3/2}\lambda_l(\beta)$ follows as in [the magnetic calculation, §3](../wilson_signed_magnetic_contact/README.md#3-the-upper-bound-at-the-same-scale): successive Bessel ratios are increasing, and the substitution $s=11t$ in the radial integral bounds the trivial representation ratio by $11^{3/2}$. The other five orientation couplings can take any fixed positive values. Applying congruence and positive min–max, then changing the six orientations successively, gives $Z_{\rm g}(\beta/11)\le11^{9V}Z_{\rm g}(\beta)$.

Taking absolute values in the modified spacetime numerator uses $|\operatorname{Pf}(CD_W(m))/\operatorname{Pf}(C)|\le9^{6V}$. The unmodified denominator has the physical lower bound $[e^{-18}(1-1/2592)^6]^V Z_{\rm g}(\beta)$. Using (2)–(4) gives
$$
 D_{\rm KL}(Q\Vert p_\beta)
 =\sup_{\phi\,\mathrm{bounded}}
 \left(\mathbb E_Q\phi-\log\mathbb E_{p_\beta}e^\phi\right)
 \le 3(D+9\log11),\qquad
 D=\log[9^6 e^{18}(1-1/2592)^{-6}].
 \tag{5}
$$
Neither the cube bound nor the change of transfer direction rotates the original fermion spin structure.

## 3. The reference law at weak coupling

Under $p_\beta$, attach an independent uniform direction in three-space to the length $(l+1)/\sqrt\beta$. For a Fourier vector of length $t$, its characteristic function is the expectation of $\operatorname{sinc}((l+1)t/\sqrt\beta)$, where $\operatorname{sinc} u=\sin(u)/u$ and $\operatorname{sinc} 0=1$. At the class angle $t/\sqrt\beta$, the $SU(2)$ character is $\sin((l+1)t/\sqrt\beta)/\sin(t/\sqrt\beta)$. The convergent character series for $w_\beta$ therefore gives the exact identity
$$
 \mathbb E_{p_\beta}\operatorname{sinc}\big((l+1)t/\sqrt\beta\big)
 =\operatorname{sinc}(t/\sqrt\beta)\,
 e^{-\beta(1-\cos(t/\sqrt\beta))}. \tag{6}
$$
Its limit is $e^{-t^2/2}$. The continuity theorem for characteristic functions implies weak convergence of the radial reference law to $\sqrt{2/\pi}\,r^2e^{-r^2/2}dr$ on $r\ge0$. At fixed $\beta$, the second derivative at zero gives $\mathbb E_{p_\beta}(l+1)^2=1+3\beta$; the factorial tails at fixed $\beta$ justify the derivative.

For any event $E$ with $0<p_\beta(E)<1$, (5) gives $Q(E)\log(1/p_\beta(E))\le3(D+9\log11)+\log2$. Reference second moments thus give tightness of the physical scaled radii. For the lower tail, $\lambda_l\le\lambda_0$ by the character integral and $|\chi_{l/2}|\le l+1$. The Haar radial formula gives $\lambda_0(\beta)\le C\beta^{-3/2}$ by comparison to $\int_0^\infty e^{-\beta s}\sqrt{s}\,ds$. Therefore
$$
 p_\beta(l\le L)\le C (L+1)^3\beta^{-3/2}\qquad (L\ge0). \tag{7}
$$
For fixed $\epsilon>0$ use $E=\{(l+1)/\sqrt\beta\le\epsilon\}$ and let $\epsilon\downarrow0$. The resulting small-radius bound is uniform. For a convergent subsequence of the physical radii along $g\downarrow0$, use each bounded continuous radial test in (5) and take the limit using (6). The same entropy bound holds relative to the Gaussian radius law. In particular every such limit is absolutely continuous on the positive real line and gives zero probability to the origin.

## 4. The signed temporal plaquette

Change the coupling of every $0i$ plaquette to $2\beta$. The pure partition decreases because $u_p\ge0$. The signed numerator bound and physical denominator lower bound from §2 show that the physical partition ratio is at most $e^{DV}$. In the kinetic basis this tilt on each direction-$i$ link is $A_l=\log[\lambda_l(2\beta)/\lambda_l(\beta)]$.

For $x>0$ and $\nu=l+1$ put $r=I_{\nu+1}(x)/I_\nu(x)$. The recurrence and derivative identities give $r'=1-(2\nu+1)r/x-r^2>0$, with positivity also following from the tilted variance in the magnetic proof. For $c>0$ set $b_c(x)=(\sqrt{x^2+c^2}-c)/x$. Then $b_{\nu+1}<r<b_{\nu+1/2}$. The upper bound follows from $r'>0$. For the lower bound the power series gives $r-b_{\nu+1}=x^3/[8(\nu+1)^3(\nu+2)]+O(x^5)$ at zero. At any contact with $b_{\nu+1}$ the Riccati derivative equals $b_{\nu+1}/x$, strictly larger than $b'_{\nu+1}=(\nu+1)b_{\nu+1}/[x\sqrt{x^2+(\nu+1)^2}]$. No first crossing from above is possible. Substitution in (1) gives
$$
 \sqrt{x^2+(l+2)^2}-x-2
 \le x\partial_x\log\lambda_l(x)=l+x(r-1)
 \le \sqrt{x^2+(l+3/2)^2}-x-3/2 . \tag{8}
$$
For $x\in[\beta,2\beta]$, rationalizing the first square root shows $\sqrt{x^2+(l+2)^2}-x\ge(\sqrt{\beta^2+(l+2)^2}-\beta)/2$. Integrating (8) against $dx/x$ yields
$$
 A_l\ge(\log2)\left[\tfrac12(\sqrt{\beta^2+(l+2)^2}-\beta)-2\right].
$$
Apply (2) on all direction-$i$ links to the bounded truncation $\min(A_l,M)$. Its convolution operator is positive and bounded above in multiplier order by the one at $2\beta$. Congruence by the common spatial multiplication and min–max bound its thermal partition by the preceding $e^{DV}$ ratio. Monotone convergence gives
$$
 \mathbb E_Q(\sqrt{\beta^2+(l+2)^2}-\beta)\le 4+2D/\log2 . \tag{9}
$$
There is also a uniform strictly positive lower bound for the expectation in (9). By (5) and (7) choose a fixed $0<\epsilon<1$ such that $Q((l+1)/\sqrt\beta>\epsilon)\ge1/2$ at every allowed coupling. On that event the integrand in (9) is at least $\epsilon^2/(\sqrt{1+\epsilon^2/4}+1)$ by monotonicity and $\beta\ge4$. This gives a two-sided bound on the same kinetic expectation throughout the mass interval.

The signed temporal plaquette is obtained by differentiating the physical partition in the coupling on precisely the $0i$ plane. In the spacetime integral its derivative is $-V\langle u_p\rangle_m$ times the partition. In the convolution basis it is $V\mathbb E_Q[\partial_\beta\log\lambda_l(\beta)]$ times the same partition. To see this, insert the directional convolution derivative in the transfer with kinetic operator in the middle, cycle the trace to the convolution-centered form and diagonalize that link. At fixed finite volume the eigenvalue derivative series converges absolutely with multiplicities, locally uniformly at $\beta>0$ by the Bessel power series. All other link factors and the Fock multiplication are bounded there. Hence the derivative and the physical trace commute. Equations (8) and (9) imply
$$
 -\big(4+2D/\log2\big)\le \beta\langle u_p\rangle_m\le2 . \tag{10}
$$
This controls the first oriented temporal plaquette moment on both mass signs. The temporal clover-square and the mixed gluino insertions in the renormalized supersymmetry Ward identity require additional estimates.

[Finite replay](verify_flux.py) · [Independent review](review.md)
