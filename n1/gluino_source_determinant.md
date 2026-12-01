# Integrating the high gluino modes in the compact gauge measure

On the periodic four-torus of side $\ell$, give the two original site masses the physical profiles $t f$ and $v h$. Here $0\le t,v\le m_*$ for a fixed physical mass $m_*$ and $0\le f,h\le1$ are fixed smooth functions. In cell units their sum in the Dirac operator is $B^\dagger A B$, where

$$
A=a(tP_+ f_a+vP_- h_a),\qquad a=\ell/N .
$$

The covariant average $B$ maps the reconstructed adjoint gluino to the sites. The orthogonal projectors $P_\pm=(1\pm\gamma_5)/2$ select the two chiralities, and $f_a,h_a$ multiply by the profiles sampled at the site centers. Let $Z_N(A)$ and $\mu_N(A)$ be the partition function and gauge probability with this source, the original Haar measure on fundamental-admissible $SU(2)$ links, and gauge factor $e^{-S_g/g^2}$ at zero theta angles. Both include every charge sector. The matrix $D=2-4BL^{-1}B^\dagger$, with $L=\not D_f+2B^\dagger B$, uses the original continuum Dirac operator $\not D_f$ in cell units. The gapped Majorana weight is $\mathcal W(L)$. The two results below concern the physical partition function, including backgrounds where its source-free weight vanishes. [Craig's reconstruction, Appendix A](https://arxiv.org/html/2610.09093v1#A1) · [Witten's zero-mode insertions, §2.3](https://arxiv.org/html/2611.05051v1#S2.SS3) · [Finite source identity](fermion_refinement.md#3-exact-factorization-with-the-coarse-gluino)

## 1. Separated sources with every topological sector retained

Suppose the supports of $f,h$ have physical distance $d>0$. For every $P>0$ there is a positive contraction $F$ on the site spinors supported on the spectral subspace

$$
                  |D|/a\le C_{P,d}\log N ,
$$

where $|D|=(D^\dagger D)^{1/2}$. It is the identity on the exact kernel. Replace $A$ by $F^{1/2}A F^{1/2}$, so that each of the four gluino fields in the two bilinears is filtered in the mass source. For all sufficiently large $N$ and every positive bare coupling,

$$
\left|\log\frac{Z_N(F^{1/2}A F^{1/2})}{Z_N(A)}\right|
+\big\|\mu_N(F^{1/2}A F^{1/2})-\mu_N(A)\big\|_{\rm TV}
\le C_{P,d,\ell,m_*} N^{-P}.
$$

Total variation is the supremum over measurable gauge events. The same comparison holds on any charge sector with positive sourced normalization. The filter depends on the gauge field through the original site Dirac matrix. On $g^2=K/\log N$, $K>0$ fixed, the two full gauge integrals can each discard fields requiring more than $C_K N^4/\log N$ site states, with a relative normalization error at most $e^{-N^4}$ after increasing $C_K$ (see §3).

**Proof through the kernel.** Write $\mathcal W(\not D_f+B^\dagger A B)$ for the nonnegative Majorana weight at a fixed field. For positive semidefinite $A$ as above,

$$
\mathcal W(\not D_f+B^\dagger A B)
=\mathcal W(L)\left|\det_{\mathbb C}\frac{D+(1-D/2)A}{2}\right|^{1/2}.
$$

The finite-rank determinant relative to $L$ follows from $BL^{-1}B^\dagger=(2-D)/4$. For strictly positive site mass, the kernel equation and the real part of the fine quadratic form first give $Bu=0$, then $\not D_f u=0$, hence $Lu=0$. The adjoint obeys the same argument. The positive-mass orientation extends along the positive cone, and continuity of the finite determinant gives the boundary values. More generally the weight increases when a positive Majorana-compatible source preserving chirality and the adjoint charge/quaternionic reality is increased in Hermitian order. This includes the original real scalar chiral profiles, their scalar site floors and the filtered sources used below. Positivity and the Majorana transpose relation alone are insufficient for a positive oriented Pfaffian; the [exact complex-weight counterexample](curvature_source_control.md#4-a-doubled-finite-pfaffian-through-every-sourced-kernel) records this restriction. On a strictly positive path with derivative $\dot A\ge0$ its log derivative is

$$
\tfrac12\operatorname{Re}\operatorname{Tr}
\big[B(\not D_f+B^\dagger A B)^{-1}B^\dagger\dot A\big]\ge0 .
$$

Indeed the Hermitian part of an invertible operator's inverse is its inverse adjoint times its Hermitian part times its inverse. The trace here is finite rank. Adding a positive scalar site mass and removing it by continuity proves monotonicity on the boundary. In particular, for $0\le A\le2$, the massless weight and $\mathcal W(L)$ bound this weight from below and above.

Put $H=\gamma_5D$, so $H^2=|D|^2=D+D^\dagger$. The [weighted wave estimate](separated_gluino_spectrum.md#5-a-finite-site-calculation-of-the-separated-physical-pairing) gives constants $c_0,\eta>0$ independent of the field and $N$. With $R=d/a$, the norm of the site wave $e^{\mathrm i uH}$ between the two supports is at most $e^{-\eta(R-c_0|u|)}$. Choose

$$
b=\frac{4c_0(P+6)\log N}{R\log2},\qquad
k=2\left\lfloor\frac{Rb}{8c_0}\right\rfloor,\qquad
F=\mathbf1_{\{|H|\le b\}}\varphi(H),\qquad
\varphi(s)=\left[\frac{\sin(Rs/(2c_0 k))}{Rs/(2c_0 k)}\right]^k ,
$$

taking $\varphi(0)=1$ and $N$ large enough that $k\ge2$. Even $k$ gives $0\le F\le1$. For $|s|>b$ one has $|\varphi(s)|\le2^{-k}$. The function $\varphi$ is the characteristic function of the sum $T$ of $k$ independent uniforms on $[-R/(2c_0k),R/(2c_0k)]$. Thus $|T|\le R/(2c_0)$ and $(1-\varphi(s))/s$ is the mean of $\int_0^T\sin(us)\,\mathrm du$. Apply the wave estimate also to $\varphi(H)$ itself. In the following matrix set the value on $\ker D$ to zero:

$$
G_{\rm high}=\frac{1-F}{H}\gamma_5-\tfrac12(1-F).
$$

The apparent inverse has a removable singularity because $1-\varphi(s)$ has a double zero at zero. Even spectral functions of $H$ commute with $D$ and $\gamma_5$. On the complement of the kernel this is $(D^{-1}-1/2)(1-F)$, hence it is skew-adjoint and exchanges chiralities. The identity term between the disjoint supports vanishes. For the part of $\varphi$ omitted at $|s|>b$ use the bounds $2^{-k}/b$ and $2^{-k}$. With $\|\cdot\|_1$ the sum of the singular values, this proves

$$
\|A^{1/2}G_{\rm high}A^{1/2}\|_1
\le 12N^4 a\sqrt{tv}\,C\big[(1+R)e^{-\eta R/2}+(1+1/b)2^{-k}\big]
\le C_{P,d,\ell,m_*}N^{-P}.
$$

Only opposite-chirality blocks occur. To compare weights without dividing by the massless Pfaffian, add a scalar site mass $\delta>0$ in cell units. Its covariance for the added source is

$$
G_\delta=(1-D/2)[D+\delta(1-D/2)]^{-1}.
$$

It is normal, has nonnegative Hermitian part, and commutes with $F$. In fact at a nonzero eigenvalue of $D$ it takes the value $z/(1+\delta z)$ with purely imaginary $z$ from $D^{-1}-1/2$, and on $\ker D$ it equals $1/\delta$. The log of the weight relative to the scalar baseline is half the log modulus of the determinant of $1+A^{1/2}G_\delta A^{1/2}$. For $0\le s\le1$ replace $G_\delta$ there by $G_\delta[F+s(1-F)]$. The matrix inside the determinant has Hermitian part at least one, so its inverse has norm at most one. Integrating its log derivative bounds the absolute log ratio between the endpoints by

$$
                     \tfrac12\|A^{1/2}G_\delta(1-F)A^{1/2}\|_1 .
$$

At the lower endpoint cyclicity of the determinant gives the source $F^{1/2}A F^{1/2}$ on the same baseline. At each fixed field and $N$, $G_\delta(1-F)\to G_{\rm high}$ in norm as $\delta\downarrow0$, including on the kernel. Exponentiate the two inequalities before taking the limit. They compare the two unnormalized weights pointwise even when both vanish. Integrating yields the log partition bound. After normalization the density ratio on their common support lies between $e^{-2C N^{-P}}$ and $e^{2C N^{-P}}$, proving the total variation bound. If one of the two chiral sources vanishes identically, the compressed high term is zero and the weights agree exactly for every field. This last equality needs only $0\le F\le1$ spectral in $|D|$ with $F(0)=1$.

## 2. Overlapping sources and the local quartic mass term

Take $g^2=K/\log N$. In this section use the original even smooth filter $\chi$ with values in $[0,1]$, zero through one and one from two on the positive axis. Put $b=g^{1/15}$ and take $G_{\rm high}=(D^{-1}-1/2)\chi(H/b)$, extended by zero on the kernel. The positive matrix $X$ on the positive site chirality is

$$
Y=a P_+G_{\rm high}P_-,\qquad X=\sqrt{f_a}\,Y h_a Y^\dagger\sqrt{f_a}.
$$

The high-mode factor in the Majorana weight is $\det_{\mathbb C}(1+tvX)^{1/2}$. Indeed the two off-diagonal blocks of $A^{1/2}G_{\rm high}A^{1/2}$ are opposite adjoints and the Schur complement gives this determinant. At every field the exact remaining site matrix before division by two is

$$
[D+(1-D/2)A](1+G_{\rm high}A)^{-1}
=D+(1-D/2)[1-\chi(H/b)]A(1+G_{\rm high}A)^{-1}.
$$

This follows by multiplying on the right and using $D G_{\rm high}=(1-D/2)\chi(H/b)$. The correction to $D$ has rank at most the number of site singular values through $2b$. The matrix on the right retains the high-mode change of the mass source. Define $Z_N^{\rm lin}(A)$ and $\mu_N^{\rm lin}(A)$ by keeping this exact remaining determinant and $\mathcal W(L)$, and replacing just the high factor by $\exp[(tv/2)\operatorname{Tr}X]$.

With $w(k)$ the free Bloch covariance vector of the [original cell average](local_gluino_mass_response.md#6-the-vacuum-subtraction-on-bounded-physical-connections), the result is

$$
\begin{aligned}
\Bigg|\log\frac{Z_N^{\rm lin}(A)}{Z_N(A)}
-\frac{t^2v^2}{4}\int_{T^4}(fh)^2\,\mathrm d^4x
\Bigg\{&
\frac{3}{4\pi^2}\left[\log(1/b)+\int_1^2\frac{\chi(s)^4-1}{s}\,\mathrm ds\right]\\
&+\frac{6}{(2\pi)^4}\int_{[-\pi,\pi]^4}
\left[|w(k)|^4-\frac{\mathbf1_{|k|<1}}{|k|^4}\right]\mathrm d^4k\Bigg\}\Bigg|
+\|\mu_N^{\rm lin}(A)-\mu_N(A)\|_{\rm TV}\\
&\le C_{K,\ell,f,h,m_*}\,g^{2/15}\sqrt{1+|\log g|}.
\end{aligned}
$$

In particular the local divergent term in the log ratio is
$[t^2v^2/(160\pi^2)]\log(\log N/K)\int(fh)^2\,\mathrm d^4x$. Both gauge laws still contain the high term linear in $tv$ to first order, which depends on the links. The rank-restricted determinant contains the remaining low-energy source dependence.

## 3. Gauge integration with the physical sources

The estimates using the original partition lower bound are on the project refinement $N\in3\mathbb N$. The fixed-field determinant comparisons in §1 have no divisibility assumption.

The logarithm added to the physical weight in §2 is nonnegative and equals

$$
\tfrac12\operatorname{Tr}[tvX-\log(1+tvX)].
$$

Denote it by $B_1$ in this proof. Since $\|X\|\le a^2/b^2$, the scalar inequalities $0\le x-\log(1+x)\le x^2/2$ and $0\le x^2/2-x+\log(1+x)\le x^3/3$ for $x\ge0$ give

$$
0\le B_1\le C_{\ell,m_*} b^{-4},\qquad
\left|B_1-\tfrac14t^2v^2\operatorname{Tr}X^2\right|
\le C_{\ell,m_*}a^2 b^{-6}.
$$

For $0\le s\le1$ multiply the physical weight by $e^{sB_1}$ and normalize the gauge integral. Uniformly in $s$, the fermion weight lies between the original massless weight and $\mathcal W(L)e^{C b^{-4}}$ for $a m_*\le2$. The [Haar plaquette upper bound and massless lower normalization](infrared_gluino_sources.md#2-suppression-at-a-fixed-cutoff-and-a-quantitative-shrinking-window), applied with coupling $\sqrt2g$ in the numerator and $g$ in the denominator, give

$$
\mathbb E_s e^{S_g/(2g^2)}\le e^{C_KN^4+C b^{-4}},\qquad
\mathbb E_s S_g\le C_{K,\ell,m_*}N^4g^2 .
$$

Here $\mathbb E_s$ is the expectation under this interpolation. The same estimate without $C b^{-4}$ applies to each physical positive source in §1, including the filtered one. With the fieldwise count $\#\{|D|\le b\}\le C(1+N^4b^4+S_g)$ for $b\le1/2$, Markov's inequality applied to the exponential bounds the §1 rank overflow under either law by $e^{-N^4}$ for a sufficiently large rank coefficient. The count includes all kernels by the lift $u\mapsto2L^{-1}B^\dagger u$. [Site count](site_mass_contact.md#1-the-site-count-and-the-inverse-square-sum)

For nonconstant profiles the sourced law can break translation invariance. Translate the partition into boxes used to choose the color frames uniformly over all $N^4$ grid shifts. In boxes of side between $L_0$ and $2L_0$, each interior-edge tree path exchange uses at most $6L_0$ plaquettes. Summed over edges, there are at most $24N^4L_0$ occurrences. Averaging the grid shift gives each plaquette of a fixed orientation multiplicity at most $24L_0$. Squaring the path estimate costs a further $6L_0$. The $O(N^4/L_0)$ boundary edges have bounded link distance to the identity. Plaquette coercivity and $L_0=\lceil g^{-2/3}\rceil$ now give the original site comparison in those frames,

$$
N^{-4}\mathbb E_{s,\mathrm{shift}}\|H-H_0\|_{\rm HS}^2
\le C_K(L_0^2 g^2+L_0^{-1})\le C'_K g^{2/3},
$$

where $H_0$ is the vacuum site matrix and the Hilbert–Schmidt norm is the square root of the sum of squared singular values. The trace being measured is invariant under each choice of frames. [Link-to-site estimate](site_mass_contact.md#2-a-comparison-of-the-high-matrix-with-the-free-covariance)

In $G_{\rm high}$ the two scalar functions of $H$ are $\chi(s/b)/s$ followed by $\gamma_5$, and $-\chi(s/b)/2$. Their Lipschitz constants are bounded by $Cb^{-2}$. In the two eigenbases of $H,H_0$, each divided difference is bounded by this constant. Consequently the root mean square Hilbert–Schmidt change of $Y$ is at most $C a N^2 b^{-2}g^{1/3}$. Each $Y$ has operator norm at most $a/b$. Expanding $Y h_a Y^\dagger$ once in each factor gives an error for $X$ of at most $C_\ell b^{-3}g^{1/3}$ in root mean square Hilbert–Schmidt norm.

At the vacuum $Y$ has symbol $-\mathrm i aP_+\gamma\cdot w(k)P_-\,\chi(s_0(k)/b)$ with $s_0(k)=(1/4+|w(k)|^2)^{-1/2}$. Its Lipschitz constant is at most $C a b^{-2}$. The square root of a smooth nonnegative $h$ on the torus is Lipschitz. Indeed Taylor's upper bound on a straight line, minimized in the gradient direction, gives $|\mathrm dh|^2\le2\|\nabla^2h\|_\infty h$. Discrete Parseval on the four one-step differences of $\sqrt{h_a}$ therefore gives vacuum commutator norm $\|Y\sqrt{h_a}-\sqrt{h_a}Y\|_{\rm HS}\le C_{\ell,h} b^{-2}$. In $X$ replace $\sqrt{f_a}Y\sqrt{h_a}$ and its adjoint by $\sqrt{f_a h_a}Y$ and its adjoint. The resulting error in $X$ is at most $C_{\ell,h}a b^{-3}$ in Hilbert–Schmidt norm.

The vacuum squared singular values of $Y$ on one chirality are $a^2 |w(k)|^2\chi(s_0(k)/b)^2$, with six spin-color components. Their squared sum is bounded by $C_\ell(1+|\log b|)$ by radial shells. Thus the preceding errors transfer to the absolute mean of $\operatorname{Tr}X^2$ by $|\|X\|_{\rm HS}^2-\|X_0\|_{\rm HS}^2|\le 2\|X_0\|_{\rm HS}\|X-X_0\|_{\rm HS}+\|X-X_0\|_{\rm HS}^2$. Here $X_0$ is the vacuum comparison with combined profile. The [free trace calculation](local_gluino_mass_response.md#7-subtracting-the-high-part-in-the-original-massless-gauge-law) applies with profile $fh$ and filter $\chi^2$. Its transition weight is $\chi^4$, its finite zone integral is the one in §2, and its integration error is at most $C[b^2+(Nb^5)^{-1}+a^2 b^{-6}+N^{-1}(1+|\log b|)]$. Since $g^{1/3}b^{-3}=b^2$, the absolute mean error in $B_1$ about the explicit term in §2 is at most the claimed rate, uniformly over all interpolating laws.

Finally, the log partition derivative along $s$ is $\mathbb E_s B_1$. For a gauge event its probability derivative is the covariance of its indicator with $B_1$. One can subtract the same deterministic term inside this covariance. Its magnitude is bounded by the absolute mean error since the centered indicator has modulus at most one. Integrating both derivatives from zero to one proves §2. These estimates leave the physical low-mode partition and the supercurrent Ward insertions to be controlled as $a\downarrow0$.

## 4. Differentiating at zero chiral mass

Return to the separated profiles and the filter $F$ of §1. For $j\ge0$ let $c_j$ be the coefficient of $t^jv^j$ in $Z_N(A)/Z_N(0)$ and $c_j(F)$ the corresponding coefficient with $F^{1/2}$ on every source leg. Thus $c_0=c_0(F)=1$. The original neutral $2j$-mass expectation is $(j!)^2 c_j$ since differentiating both sources gives an even total sign. For every fixed $j\ge1$, every $P>0$, every $g>0$, and sufficiently large $N$, the filter of §1 satisfies

$$
\boxed{\displaystyle
\big|\sqrt{c_j}-\sqrt{c_j(F)}\big|
\le \sum_{\substack{i=1,\ldots,j\\\mathrm{omitted\ factors}}}
C_{j,P,d,\ell}^{\,i}N^{-iP}\sqrt{c_{j-i}(F)} .}
$$

In particular the original connected opposite-chirality mass pair, whose one-point means vanish, has absolute error in its **square root** at most $C_{P,d,\ell}N^{-P}$ with just this physical energy window. For higher $j$ the displayed estimate identifies the lower moments that control differentiation. A bound for the real partition ratio alone would not justify taking these derivatives.

**Proof.** At an invertible field, the fixed-field ratio is the product of $1+tv x^2$ over the singular values $x$ of $a\sqrt{f_a}\,P_+(D^{-1}-1/2)P_-\sqrt{h_a}$, with one entry per quaternionic line. This follows from the chiral Schur complement in §2 and the twofold complex multiplicity due to charge conjugation. The zero singular values can be included, giving $n=3N^4$ entries. The filtered ratio uses instead $(D^{-1}-1/2)F$ in the same expression. Let $(x_1,\ldots,x_n)$ and $(y_1,\ldots,y_n)$ be the two ordered singular lists. By the wave bound before taking the trace norm in §1, their coordinate differences have magnitude at most

$$
\delta_N=a C\big[(1+R)e^{-\eta R/2}+(1+1/b)2^{-k}\big],\qquad
\sqrt n\,\delta_N\le C_{P,d,\ell}N^{-P}.
$$

This is singular-value min–max applied to the separated high block. The coefficient of order $j$ at these links is the elementary symmetric polynomial $e_j(x^2)$ of the squared entries, the sum over $j$-element subsets of their products. Its square root is the Euclidean norm of the list of products of $j$ distinct $x$ entries. Expand each product about its $y$ entries. For a fixed subset, the contribution with $i$ differences is bounded by $\delta_N^i$ times the sum of the products remaining after omitting $i$ entries. Cauchy–Schwarz within that sum costs $\binom ji$ in the squared norm. Each remaining subset occurs in $\binom{n-j+i}{i}$ larger subsets. The triangle inequality therefore gives

$$
\big|\sqrt{e_j(x^2)}-\sqrt{e_j(y^2)}\big|
\le\sum_{\substack{i=1,\ldots,j\\\mathrm{omitted\ factors}}}
\binom ji^{1/2}\binom{n-j+i}{i}^{1/2}
\delta_N^{\,i}\sqrt{e_{j-i}(y^2)} .
$$

For the balanced coefficient only charge zero contributes. Indeed a contraction on the Dirac kernel complement pairs opposite chiralities, while all zero modes must be saturated, so the two chiral kernel dimensions must agree. The same argument applies to the filtered chiral sources. On any such singular field replace the kernel of $D$ by $(1/2+G_r)^{-1}$ there, where the positive-from-negative block of the skew matrix $G_r$ is $r$ times a quaternionic unitary between the two kernels. Keep the complementary matrix and $F$ fixed. Both filter and identity equal one on the kernel, so the separated high difference just bounded is unchanged for every $r>0$. Multiply the last inequality by the square root of the unnormalized massless weight of this replacement. As $r\to\infty$, each weight times its coefficient tends to the corresponding finite saturated coefficient. This follows from the finite Berezin polynomial with the fixed contact term, or its oriented Pfaffian minors. Its orientation is the continuous one along the positive-mass prescription. [Balanced kernel regularization](local_gluino_mass_response.md#3-the-neutral-four-mass-coefficient-at-zero-mass)

All coefficients in this argument are nonnegative. Take the $L^2$ norms of their square roots in the link measure $e^{-S_g/g^2}\,\mathrm dH/Z_N(0)$, where $\mathrm dH$ is Haar measure. The reverse triangle inequality followed by Minkowski gives the claimed bound using $\binom{n-j+i}{i}\le n^i$. This step retains the saturated contribution to $c_j$ even if the source-free gauge probability of its support is zero.

There is also simultaneous control of every coefficient, using the physical positive polynomial at the radius $u\in[0,m_*^2]$ for normalization. With $n=3N^4$ as above,

$$
\sum_{\substack{j=0,\ldots,n\\\mathrm{neutral\ source\ orders}}}
 u^j|c_j-c_j(F)|
\le C_{P,d,\ell,m_*}N^{-P}
\sum_{\substack{j=0,\ldots,n\\\mathrm{neutral\ source\ orders}}}u^jc_j .
$$

At an invertible field, divide the coefficients $u^j e_j(x^2)$ by $\prod_i(1+u x_i^2)$. The resulting distribution is the law of the sum of independent Bernoulli variables with success probabilities $u x_i^2/(1+u x_i^2)$. Both $\log(1+u x^2)$ and $u x^2/(1+u x^2)$ have derivatives in $x\ge0$ of magnitude at most $\sqrt u$, by $2\sqrt u x\le 1+u x^2$. Therefore the two log normalizations differ by at most $n\sqrt u\,\delta_N$. Using one common uniform variable for each corresponding Bernoulli pair makes the probability of any mismatch at most $n\sqrt u\,\delta_N$. The sum of the absolute differences of the unnormalized coefficients, divided by the physical polynomial value, is at most $2n\sqrt u\,\delta_N+e^{n\sqrt u\,\delta_N}-1$. The cutoff choice in §1 gives $n\delta_N\le C_{P,d,\ell}N^{-P}$. Multiply by the source-free weight, pass through a balanced kernel as above, and integrate. In particular, on the complex circle $|z|=u$ the absolute error of the neutral generating polynomial is bounded by the same right-hand side. The bound allows zeros of the physical polynomial.
