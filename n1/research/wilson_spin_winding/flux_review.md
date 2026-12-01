# Low singular values from quantized smooth Abelian flux in the Wilson regulator

Independent derivation by OpenAI Codex, November 24, 2026.

Let the four-dimensional lattice have period $N$, divisible by an integer $L$. Use the adjoint $SU(2)$ Wilson matrix $D_W(m)$ at dimensionless bare mass $m$, with Wilson parameter one. In each of the coordinate planes $(1,2)$ and $(3,4)$ introduce fundamental diagonal links, writing $\operatorname{diag}(u,\bar u)$ for the matrix with upper-left entry $u$. For local integer coordinates $(r,s)\in\{0,\ldots,L-1\}^2$, periodically repeat the cell links

$$
u_y(r,s)=e^{-2\pi i r/L^2},\qquad
u_x(r,s)=
\begin{cases}
1&r<L-1,\\
e^{2\pi i s/L}&r=L-1.
\end{cases}
$$

The upper-left plaquette is $e^{-2\pi i/L^2}$ throughout both planes, including each double seam. All mixed plaquettes are the identity. With the project normalization the gauge action before division by $g^2$ is exactly $8N^4(1-\cos(2\pi/L^2))$. The complexified charged adjoint line spanned by the upper off-diagonal matrix sees $u^2$. A vector on this complex line is an admissible test vector for the singular values of the full complex Wilson matrix.

## Cell spinors in all allowed thermal characters

Use continuum unit-cell coordinates $(x,y)$ in either plane and $h=1/L$. Write $B=4\pi$ for the charged curvature magnitude and $\nabla_x=\partial_x$, $\nabla_y=\partial_y-i Bx$ for its covariant derivatives. For any two Bloch angles $\phi_x,\phi_y\in[-\pi,\pi]$, the following smooth section is nonzero:

$$
f(x,y)=\sum_{n\in\mathbb Z\ \mathrm{theta\ series}}
 e^{i n\phi_x+i(Bn+\phi_y)y}
 e^{-\frac B2(x-n-\phi_y/B)^2}.
$$

Reindexing gives $f(x+1,y)=e^{i\phi_x+iBy}f(x,y)$ and $f(x,y+1)=e^{i\phi_y}f(x,y)$. These phases agree with exactly the squared seam links above when the lattice amplitudes on successive cells are multiplied by the Bloch phases. Differentiation termwise gives

$$
(\nabla_x+i\nabla_y)f=0,\qquad
[\nabla_x,\nabla_y]=-iB,\qquad
-(\nabla_x^2+\nabla_y^2)f=B f .
$$

Different Fourier terms are orthogonal in $y$ on $[0,1]$ since $B=4\pi$. Their Gaussian norms tile the real $x$ axis:

$$
\int_{[0,1]^2}|f|^2\,dx\,dy
=\int_{\mathbb R}e^{-Bt^2}\,dt=\frac12 .
$$

The theta series and its finitely many covariant derivatives have uniform sup norm on any fixed enlarged cell, by Gaussian domination, independently of the phases. For Euclidean Hermitian Dirac matrices choose a unit spinor $v$ with $\gamma_1\gamma_2v=\gamma_3\gamma_4v=i v$. The two commuting spin involutions $-i\gamma_1\gamma_2,-i\gamma_3\gamma_4$ have trace zero and traceless product, so the common $+1$ projection has trace one. The product $\psi=f(x_1,x_2)f(x_3,x_4)v$ obeys

$$
\sum_{\mu\ \mathrm{axes}}\gamma_\mu\nabla_\mu\psi=0,\qquad
-\sum_{\mu\ \mathrm{axes}}\nabla_\mu^2\psi=2B\psi,\qquad
\int_{[0,1]^4}|\psi|^2\,d^4x=\frac14.
$$

In particular $h^4\sum_{\rm cell}|\psi(hn)|^2\ge1/8$ at all sufficiently large $L$, since the uniform first-derivative bound on $|\psi|^2$ controls the rectangular quadrature error by $Ch$.

## Signed mass and the singular-value count

Let $T_\mu$ be the unitary forward charged covariant shift with the seam factors included. On this sample it is the exact continuum parallel shift by $h$ in axis $\mu$, with the Bloch boundary identification. Write

$$
D_W(m)=m+\frac12\sum_{\mu\ \mathrm{axes}}
\big[\gamma_\mu(T_\mu-T_\mu^\dagger)+2-T_\mu-T_\mu^\dagger\big].
$$

Taylor's formula for each one-axis parallel shift gives the centered Dirac term $h\sum\gamma_\mu\nabla_\mu\psi$ with uniform pointwise remainder bounded by $Ch^3$, and the Wilson term $-h^2\sum\nabla_\mu^2\psi/2$ with remainder bounded by $Ch^4$. The lower sampled norm therefore gives

$$
\frac{\|D_W(m)\psi\|_2}{\|\psi\|_2}
\le |m+4\pi/L^2|+C/L^3 .
$$

For full-lattice spin angles $\theta_\mu\in\{0,\pi\}$, extend a cell amplitude by the phase $e^{i\phi_\mu}$ on translating by $L$ in axis $\mu$, with $e^{i(N/L)\phi_\mu}=e^{i\theta_\mu}$. There are $(N/L)^4$ such characters, including when one original spin is thermal. Each amplitude is nonzero. Cell translations preserve the periodic link coefficients, so $D_W$ preserves the characters. Both the input vectors and their images from distinct characters are mutually orthogonal. The singular-value min–max principle yields

$$
\#\left\{\sigma(D_W(m))\le |m+4\pi/L^2|+C/L^3\right\}\ \ge\ (N/L)^4 .
$$

The count uses one charged line and one spinor in each character. At $N=L^2$, $m=0$ this gives at least $N^2$ singular values below $C'/N$. At $N=L^3$ and $|m+4\pi/L^2|\le c/L^3$ it gives at least $N^{8/3}$ singular values below $(C+c)/N$. Both violate any configurationwise bound $A N^4 t^3+B'(Nt)^\gamma$ with fixed $A,B',\gamma>0$ at that threshold. Changing to the dimensionless threshold $H_0t$ of the [common polynomial estimate](operator_review.md) only rescales constants when $H_0$ is its fixed Wilson norm bound.

One can prescribe the logarithmic bare mass $m_N=-a/\log N$ with any fixed $a>0$. Take $N$ to be $L$ times the nearest integer to $e^{a L^2/(4\pi)}/L$. Since $|N-e^{aL^2/(4\pi)}|\le L/2$, the mean-value theorem gives $|m_N+4\pi/L^2|\le C_a L^{-3}e^{-aL^2/(4\pi)}$ for large $L$. The same count then gives at least $N^4/L^4$ singular values at $t=C_a'/L^3$. At this threshold $N^4 t^3/(N^4/L^4)=O_a(L^{-5})$ and $(Nt)^\gamma/(N^4/L^4)=O_a(N^{\gamma-4}L^{4-3\gamma})$, tending to zero for each fixed $0<\gamma\le4$. These last two estimates concern the stated threshold on that subsequence.

## Higher-order tuning on the same explicit backgrounds

In either plane put $A=\nabla_x+i\nabla_y$ and $H=\nabla_x-i\nabla_y$. Then $Af=0$, $A^\dagger=-H$ and $[A,H]=-2B$. Acting on $f$, the identity $(\nabla_x^3+i\nabla_y^3)f=H^3 f/4$ follows by cubing $(A+H)/2$ and $(A-H)/2$ and applying the commutator. Also $AH^4 f=-8B H^3 f$. Subscripts on these operators below distinguish the two coordinate planes. Therefore the correction

$$
\psi(h)=\psi+\frac{h^2}{192B}(H_1^4+H_2^4)\psi
$$

cancels the centered Dirac term of order $h^3$ in $D_W(-Bh^2)\psi(h)$. The Wilson and mass terms acting on the correction start at $h^4$. This gives $N^3$ singular values at threshold $C/N$ for $N=L^4$ and $|m+4\pi/L^2|\le c/L^4$.

For each fixed integer $r\ge3$ the argument extends to order $h^r$. Take a four-spinor of norm one multiplying the scalar product of the theta sections, and normalize the scalar product in the continuum cell. The spinor chosen above, multiplying its normalized scalar section, gives the vacuum $\psi$. Generate the space of finite linear combinations of $H_1^{n_1}H_2^{n_2}$ applied to that scalar section with all four spin components. Distinct oscillator levels are orthogonal and every raised state has positive norm: these statements follow from $A^\dagger=-H$, $[A,H]=-2B$ and $Af=0$. All matrix elements in the normalized oscillator basis are independent of the Bloch angles. Every finite differential Taylor coefficient of the parallel shifts preserves the space because the $\nabla_\mu$ are linear combinations of the raising and lowering operators.

Use the Hermitian chirality matrix $\gamma_5=\gamma_1\gamma_2\gamma_3\gamma_4$ and the continuum Hermitian operator $K=\gamma_5\sum_{\mu\ \mathrm{axes}}\gamma_\mu\nabla_\mu$. On oscillator levels $(n_1,n_2)$ and spin eigenvalues $s_1,s_2\in\{-1,1\}$ of $-i\gamma_x\gamma_y$ in each plane, the squared operator acts by

$$
K^2=B(2n_1+1-s_1)+B(2n_2+1-s_2).
$$

Indeed the scalar Laplacian in each plane acts by $B(2n+1)$, using the commutator, and the spin curvature contributes $-Bs$. The unique vacuum in this cyclic space has both levels zero and $s_1=s_2=1$. On the orthogonal complement $K(K^2)^{-1}$ inverts $K$, preserving finite combinations. Other independent zero modes of the full line bundle are outside this invariant calculation.

Expand $\gamma_5D_W(m)$ formally in $h$ using the one-axis parallel derivatives. Its first operator coefficient is $K$. Suppose the field coefficients and real mass coefficients through the previous step annihilate all terms of order less than $h^j$, starting with $j=2$. Write $R_j$ for the residual coefficient at this order before adding the new mass and field corrections. If $m_j$ multiplies $h^j$ in $m$ and $\psi_{j-1}$ multiplies $h^{j-1}$ in the field, the next equation is

$$
K\psi_{j-1}=-R_j-m_j\gamma_5\psi,\qquad
m_j=-\frac{\langle\psi,R_j\rangle}{\langle\psi,\gamma_5\psi\rangle}.
$$

The denominator is $-1$ in this orientation. The numerator is real because it is the order-$j$ coefficient in the expectation of the Hermitian approximating operator in the already corrected field. Every lower coefficient of its action on that field vanishes. Fix $\psi_{j-1}$ orthogonal to $\psi$ and use the stated inverse. This proves existence and uniqueness at every finite step, with coefficients independent of the Bloch angles. The exact formal relation $D_W(-h,m)=\gamma_5D_W(h,m)\gamma_5$ interchanges the signs of all one-axis displacements. Uniqueness after restoring the vacuum sign implies all odd mass coefficients vanish.

At order two $m_2=-B$ and $\psi_1=0$. At order four the expectation of $(-\sum\nabla_\mu^2/2-B)\psi_2$ vanishes by self-adjointness. The coefficient of the fourth-order Wilson term is $-\sum\nabla_\mu^4/24$. Since $\nabla_x^2f=(H^2f-2Bf)/4$, its squared norm relative to $f$ is $3B^2/4$ by $[A,H]=-2B$. The $y$ direction has the same squared norm. Thus $m_4=3B^2/24=B^2/8$.

For each fixed $r$ retain mass terms $m^{(r)}(h)=\sum_{2\le j<r\ \mathrm{Taylor\ orders}} m_jh^j$ and field terms through degree $r-2$. Every required derivative of each field coefficient has phase-uniform sup norm by the theta series. The corrected sample has a uniformly positive sampled norm for large $L$, by the same quadrature estimate. Taylor's integral remainder and the same character min–max argument now yield

$$
\#\left\{\sigma(D_W(m))\le |m-m^{(r)}(1/L)|+C_rL^{-r}\right\}\ge(N/L)^4 .
$$

In particular $N=L^r$ gives $N^{4-4/r}$ singular values below $(C_r+c)/N$ throughout $|m-m^{(r)}(1/L)|\le c/N$. The estimate is for each fixed order. No limiting series over $r$ is required.

## Exact homogeneous kernels at each prescribed signed mass

For original thermal spin order the directions so $4$ is antiperiodic. Write $e_i$ for the three orthonormal color axes and $J_i u=e_i\times u$ for their real infinitesimal rotations. Use spatially and temporally constant fundamental links whose adjoints are

$$
e^{tJ_1},\qquad e^{tJ_2},\qquad I,\qquad e^{(\pi/N)J_3}.
$$

These are lifted by $\exp(-it\sigma_i/2)$ on the corresponding axes, with the temporal angle $\pi/N$. For $c=e_1+i e_2$ one has $(J_1+iJ_2)c=0$ and $J_3c=-ic$. Choose any spinor $v$ with $\gamma_2v=i\gamma_1v$. The thermal mode $\psi(n)=e^{i\pi n_4/N}c\otimes v$ is fixed by the entire forward temporal covariant shift. The odd part of the two spatial shifts acts on its constant polarization by $\sin t\,(J_1+iJ_2)c\otimes\gamma_1v=0$. If $P_i$ denotes orthogonal projection onto color axis $i$, the two even parts give $(1-\cos t)(2I-P_1-P_2)c=(1-\cos t)c$. Consequently

$$
D_W(m)\psi=(m+1-\cos t)\psi,\qquad
\cos t=1+m\quad(-2\le m\le0).
$$

The two-dimensional spin space for $c$ and the two-dimensional space obeying $\gamma_2v=-i\gamma_1v$ with $e^{-i\pi n_4/N}\bar c$ give at least four independent complex exact zero modes. With two orthogonal rotation axes of angles $t,u$ the fundamental plaquette deficit is $2\sin^2(t/2)\sin^2(u/2)$, by the Pauli multiplication rule. Hence the exact action density at the specified mass is

$$
\frac{S_W}{N^4}=2m^2+8|m|\sin^2(\pi/(2N)).
$$

Thus the deterministic count at arbitrarily small threshold fails at every prescribed mass in this interval. On $m_N=-a/\log N$ even the maximum elementary plaquette deficit tends to zero. The extensive near-kernel counts on the constant-flux lattices concern a larger specified threshold and a growing multiplicity.

## A lower bound for the positive majorant at arbitrarily small threshold

Let $M=-m\in(0,1]$. Take the unit fundamental flux in both planes on a single cell, $L=N$. Its adjoint connection is the lattice parallel transport of the fixed smooth connection on the unit torus above. The two charged complex lines have first Chern classes $\pm2(\omega_{12}+\omega_{34})$, where the coordinate two-forms have unit periods, and the neutral line has zero class. Integrating half the square of the Chern class on each of the two lines gives absolute total index $8$. The adjoint bundle is an $SU(3)$ bundle in its defining representation. At Wilson parameter mass $M=1$, Adams's torus theorem for lattice transcripts gives this same absolute value of $-\operatorname{Tr}\operatorname{sign}(\gamma_5D_W(-1))/2$ for every sufficiently large $N$. The trivial connection gives zero. [Adams, Eqs. (16)–(17)](https://arxiv.org/html/hep-lat/0009026)

The adjoint plaquette deviation in operator norm is $\varepsilon_N=2\sin(2\pi/N^2)$. The Hernández–Jansen–Lüscher estimate for $M=1$ and the norm perturbation from changing mass give

$$
s_{\min}(\gamma_5D_W(-M))\ge
\sqrt{1-30\varepsilon_N}-|1-M| .
$$

Indeed $D_W(-M)-D_W(-1)=(1-M)I$. The underlying bound uses only norms of commutators of unitary shifts. Interpolating the flat spin phases from periodic to thermal preserves these norms and hence preserves the index at either endpoint. Therefore for every sufficiently large $N$ and $1-\sqrt{1-30\varepsilon_N}<M\le1$ the two endpoint Hermitian matrices are invertible and have different numbers of negative eigenvalues. This includes $M=a/\log N$ for every fixed $a>0$ and sufficiently large $N$. [Hernández, Jansen and Lüscher, Eqs. (2.15)–(2.16)](https://arxiv.org/abs/hep-lat/9808010)

Choose a smooth path $U(s)$ of fundamental link configurations, $0\le s\le1$, joining the two endpoints in the full compact product group. For every link configuration $V$ in a fixed open identity neighborhood the pointwise products $VU(0)$ and $VU(1)$ retain the respective inertias, by the endpoint gaps. Thus every path $VU(s)$ encounters a zero singular value. The matrices along all the paths have a common finite Lipschitz constant in $s$, say $C\ge1$, by smoothness and compactness at fixed $N$. Each $V$ therefore has a set of $s$ of length at least $t/C$ where the least singular value is at most $t$, for $0<t\le1$. Integrate over $s$ and this neighborhood with product Haar measure. For each $s$, right translation by $U(s)$ preserves Haar measure, so the full Haar probability of the event is at least the neighborhood probability times $t/C$.

The exact common polynomial majorant $W$ of the [spin comparison](operator_review.md) is everywhere strictly positive and continuous. At each fixed $N,g>0,m$, its normalized density times the Wilson gauge weight has a strictly positive minimum on compact link space. Therefore there is $c_{N,g,m}>0$ such that

$$
\mathbb E_W\#\{\sigma(D_W(m))\le t\}\ge c_{N,g,m}\,t
\qquad (0<t\le1).
$$

In this mass range the proposed all-threshold estimate $A N^4 t^3+B'(Nt)^\gamma$ with $\gamma>1$ thus fails even at one fixed qualifying period. Taking $t\downarrow0$ proves the contradiction irrespective of how small $c_{N,g,m}$ is. The linear lower bound is compatible with $0<\gamma\le1$. Its coefficient has no volume-uniform lower bound in this proof, and it gives no contradiction to an integrated estimate of order $N$.
