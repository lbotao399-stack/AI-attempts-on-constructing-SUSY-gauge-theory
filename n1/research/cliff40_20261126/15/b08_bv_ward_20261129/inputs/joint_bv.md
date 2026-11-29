# A classical lattice master action for untwisted four-dimensional Yang–Mills

**Theorem.** On a periodic four-torus with positive integer periods in lattice units, pure $\mathcal N=1$ Yang–Mills with Lie algebra $\mathfrak{su}(2)$ admits a gauge-fixed Batalin–Vilkovisky (BV) lattice action analytic near the trivial configuration. Its classical master equation contains gauge symmetry, both components of the Weyl supercharge and both components of its conjugate, and translations. Each Taylor coefficient with local external fields has exponential spatial decay uniform in the periods. Its bosonic lattice variable is a Lie-algebra-valued potential. The theorem concerns the vacuum chart, tree level and the trivial bundle.

## 1. Continuum master action

Use the pure-vector specialization of the classical Slavnov identity of Maggiore, Piguet and Wolf. Delete the matter multiplets and set the $R$-ghost to zero. Write $\epsilon,\bar\epsilon$ for their independent commuting Weyl supersymmetry ghosts and $\xi^\mu$ for their odd translation ghost. Here $\mu$ labels a flat spacetime frame and $\sigma^\mu$ is the Weyl matrix in the source. The ghost differential contains

$$
s\xi^\mu=-2\epsilon\sigma^\mu\bar\epsilon,\qquad
s\epsilon=s\bar\epsilon=0 .
$$

The gauge ghost variation contains $-2\mathrm i(\epsilon\sigma^\mu\bar\epsilon)A_\mu$. The continuum action contains the square of the gluino antifield. In the source's Weyl convention its integrand is $-g^2\|\epsilon\lambda^*-\bar\epsilon\bar\lambda^*\|^2/2$, where $g$ is the gauge coupling and the square contracts adjoint colors bilinearly. These terms implement field-dependent gauge transformations and on-shell closure. The graded polynomial identity and integration by parts extend to the complexified Euclidean fields on the flat torus. Use the project's Euclidean Majorana bilinear for the independent Grassmann spinor components. The erratum allows independent gauge-field and gluino wave-function counterterms. Our input is the classical identity. [Maggiore–Piguet–Wolf, §2 and erratum](https://arxiv.org/abs/hep-th/9507045) · [Euclidean spin and color conventions](constant_quartic.md)

For a nondegenerate gauge-fixed kinetic operator use Feynman gauge. In the nonminimal sector take $s\bar c=b-\mathrm i\xi^\mu\partial_\mu\bar c$ as the multiplier, using the source identity $s^2\bar c=0$. This triangular change of coordinate with the dual antifield change is canonical. Denote this independent multiplier by $b$ in the gauge fermion $\int\langle\bar c,\partial^\mu A_\mu-g^2 b/2\rangle$, where $c,\bar c$ are the gauge ghost and antighost. Shifting antifields by its gradient preserves the bracket. At $b^*=0$ the multiplier occurs as $\langle b,\partial^\mu A_\mu+\bar c^*\rangle-g^2\langle b,b\rangle/2$. Its stationary elimination gives $\|\partial^\mu A_\mu+\bar c^*\|^2/(2g^2)$. The $b,b^*$ term in the master equation vanishes at that stationary point. The resulting functional $S(\phi,\phi^*)$, with fine fields $\phi=(A,\lambda,c,\bar c)$, obeys

$$
\tfrac12(S,S)_\phi+s\xi^\mu\partial_{\xi^\mu}S=0 .
$$

Here $(\, ,\,)_\phi$ pairs each field variation with its antifield variation with canonical left and right BV derivatives. Integration and the invariant adjoint pairing are understood for fine fields. With rigid ghosts and antifields zero, the free kinetic operators are $-\Delta/g^2$ on the four gauge components, $C\not\partial/g^2$ on the gluino and $-\Delta$ between the ghost and antighost. The flat Laplacian is $\Delta=\partial^\mu\partial_\mu$, $\not\partial=\gamma^\mu\partial_\mu$ uses the Euclidean Clifford matrices, and $C$ is the charge conjugation matrix.

## 2. A smooth block with a gap for fine fluctuations

Let $B$ average each component against Craig's weights $\rho_i(y)$ at each lattice site $i$. Each covering-space weight is nonnegative, has integral one and is supported in $Q_i=i+[-13/8,13/8]^4$. Their translates sum to one. Periodize the weights for the torus. The transpose $B^T$ in the BV pairing extends coarse covectors with the same weights. In the Hilbert estimates $B^\dagger$ is the adjoint for the positive flat inner products. Write $P=B^\dagger B$. Jensen's inequality gives $\|B\|\le1$ and $P1=1$. [Craig, Appendix A.1, Eqs. (137)–(142)](https://arxiv.org/html/2610.09093v1#A1.SS1)

For every periodic $H^1$ component $u$, the weighted mean $(Bu)_i$ minimizes the weighted squared error. Compare it with the unweighted mean $u_{Q_i}$ on the covering cube. Since $0\le\rho_i\le1$, the first nonzero Neumann eigenvalue of the cube is $(4\pi/13)^2$, and each point is covered with multiplicity at most $4^4$,

$$
\begin{aligned}
\|u\|^2-\|Bu\|^2
 &=\sum_{\substack{i\ \mathrm{mod\ periods}\\\text{lattice sites}}}
     \int_{Q_i}\rho_i(y)|u(y)-(Bu)_i|^2\,\mathrm dy\\
 &\le\sum_{\substack{i\ \mathrm{mod\ periods}\\\text{lattice sites}}}
      \int_{Q_i}|u-u_{Q_i}|^2
 \le (52/\pi)^2\|\nabla u\|^2 .
\end{aligned}
$$

Use the gauge Gaussian $3\|v_A-BA\|^2/g^2$, the Majorana Gaussian $(v_\lambda-B\lambda)^TC(v_\lambda-B\lambda)/g^2$, and the paired ghost Gaussian $6\langle v_{\bar c}-B\bar c,v_c-Bc\rangle$. The collective coarse field is $v$. The bilinear Gaussian on the odd fields uses Grassmann multiplication. Write their sum as $G(v-B\phi)$ and its graded Hessian as $\alpha$. The precisions $6$ and $2$ are in unit lattice spacing, with the scalar precision for the ghost. Stripping off constant invertible pairings, the fine stationary Hessians at zero are

$$
-\Delta+6P,\qquad \not\partial+2P,\qquad -\Delta+6P .
$$

The first operator has quadratic form at least $\min\{6,(\pi/52)^2\}\|u\|^2$. For the second take $\|u\|=1$ and put $r=\|(\not\partial+2P)u\|$. Anti-Hermiticity and the Clifford relation give

$$
2\|Bu\|^2\le r,\qquad
\|\nabla u\|=\|\not\partial u\|\le r+\sqrt{2r}.
$$

When $r\le1$ the preceding cube estimate gives

$$
1\le r\bigl[\tfrac12+(52/\pi)^2(1+\sqrt2)^2\bigr].
$$

The same estimate holds with $-\not\partial$ in place of $\not\partial$. The Dirac block has closed range and trivial adjoint kernel, hence is onto. The Laplace block is positive self-adjoint and bounded below. Both inverses have volume-independent $L^2$ bounds. The smooth finite-range kernel $P$ maps $L^2$ boundedly into every fixed Sobolev space, uniformly in the periods, by differentiating its weights and using bounded overlap. The flat Fourier elliptic estimates then give uniform inverse bounds $H^{s-2}\to H^s$ and $H^{s-1}\to H^s$ for the Laplace and Dirac blocks respectively.

## 3. The stationary action and its master equation

Set the fine antifield to $B^Tv^*$, with $v^*$ the coarse antifield. For each sufficiently small set of coarse data, let $\phi$ be the solution near zero of

$$
0=\partial_\phi\bigl[S(\phi,B^Tv^*)+G(v-B\phi)\bigr],\qquad
S_{\rm lat}(v,v^*)=S(\phi,B^Tv^*)+G(v-B\phi).
$$

Existence follows from the analytic implicit function theorem. For example, use $H^4$ for each field, with Euler derivatives in $H^2$ for $A,c,\bar c$ and $H^3$ for $\lambda$. In four dimensions $H^3$ is a multiplication algebra and $H^4$ acts by bounded multiplication on $H^2$. The local polynomial Euler derivatives have at most two derivatives in the boson and ghost equations and at most one in the gluino equation. These orders give the stated Sobolev maps. Coarse antifields enter as smooth functions. The linearization in $\phi$ is precisely the isomorphism of §2. For graded coefficients one may use any finite Grassmann algebra, first solve for the commuting body, then lift by its nilpotent ideal using the same linearization. The derivatives at zero define the same graded Taylor coefficients in all such algebras. This constructs an analytic germ in commuting variables and the exterior expansion in odd variables at fixed volume.

At the stationary solution the derivatives in the canonical pair read

$$
\partial_v S_{\rm lat}=G',\qquad
\partial_\phi S=B^T G',\qquad
\partial_{v^*}S_{\rm lat}=B\,\partial_{\phi^*}S .
$$

Here $G'$ is evaluated at $v-B\phi$. Each equality uses the corresponding right or left derivative from the BV bracket. Since $B$ is even and field-independent, moving it across the canonical contraction produces exactly its graded transpose. Rigid-ghost differentiation of the stationary action differentiates only $S$. Inserting these identities gives

$$
\boxed{\tfrac12(S_{\rm lat},S_{\rm lat})_v+s\xi^\mu\partial_{\xi^\mu}S_{\rm lat}
 =\left[\tfrac12(S,S)_\phi+s\xi^\mu\partial_{\xi^\mu}S\right]_{\phi,\,B^Tv^*}=0.}
$$

Equivalently one can adjoin the unblocked antifield of $\xi$ with its canonical term. The underlying Gaussian BV transformation is the classical stationary version of the blocking construction of Igarashi, Itoh and So. The gap and regularity estimates above justify its use from continuous fields to finitely many site variables here. [Igarashi–Itoh–So, §§2–3](https://arxiv.org/abs/hep-th/9912262)

At zero antifields the single-supersymmetry-ghost coefficients give the interacting Ward identities for both chiralities at every field order. The coefficients with one antifield and two supersymmetry ghosts give closure with the induced translation, gauge variation and terms proportional to the field equations. In particular the coarse translation acts by blocking the fine translation at the stationary lift. At zero rigid ghosts and antifields, $\partial_v S_{\rm lat}=0$ is equivalent to $v=B\phi$ and $\partial_\phi S=0$, since $\alpha$ is invertible. Thus near the vacuum blocking and the stationary lift are inverse on the gauge-fixed classical solution germs.

The four generators act on the physical free multiplet. On the covering lattice impose the Bloch condition $\phi(y+i)=e^{\mathrm i k\cdot i}\phi(y)$ for integer translations $i$. At real momentum the argument of §2 applies on these unitary fibers. The kernel of the coarse Hessian is $B$ applied to the kernel of the fine kinetic operator, by the stationary equivalence above. The latter has a zero only at $k=0$ modulo $2\pi$. To examine the physical pole, continue $k$ to small complex momentum. Conjugating the fine differential operators by $e^{\mathrm i k\cdot y}$ shifts their derivatives by $\mathrm ik$. For $P$ the finite-range kernel is multiplied by $e^{\mathrm ik\cdot(z-y)}$. Invertibility at $k=0$ therefore extends to the fine fluctuation Hessian on a complex neighborhood. On $k^2=0$ a transverse gauge plane wave and a gluino plane wave with $(\gamma^\mu k_\mu)\lambda=0$ block to the same plane waves multiplied by $\widehat\rho(k)$, the Fourier transform of the weight at the origin. It is nonzero near zero since $\widehat\rho(0)=1$. Their free stationary lifts are the original fine waves. The divergence of the continuum supersymmetry variation of the gauge wave vanishes by the gluino equation, so the Feynman gauge fixing supplies no compensating longitudinal source on these waves. Both Weyl variations act by the continuum transformations multiplied by the same $\widehat\rho(k)$. The induced translation is multiplication by $\mathrm i k_\mu$ for the generator $\partial_\mu$, with the usual gauge quotient on gauge polarizations.

## 4. Spatial decay

Fix $s=4$. Smooth the periodic distance to a source cell by convolution with a fixed smooth compactly supported unit-integral kernel. The resulting $f$ differs from this distance by a bounded constant and all its positive derivatives through order $s+2$ are uniformly bounded. For either Hessian $H$ of order $m=1,2$, conjugation by $e^{t f}$ shifts $\partial_\mu$ by $-t\partial_\mu f$. In $P(y,z)$ the new factor is $e^{t(f(y)-f(z))}$, with $y,z$ at most $13/2$ apart on its support. The integral-kernel row and column bounds, also after differentiation, give

$$
\|e^{t f}He^{-t f}-H\|_{H^s\to H^{s-m}}\le C_s |t|\qquad (|t|\le1).
$$

Choose $t>0$ so the product of the right-hand bound with the inverse norm of §2 is below $1/2$ for both blocks. The inverse Neumann series now gives an $H^{s-m}\to H^s$ bound for $e^{tf}H^{-1}e^{-tf}$ uniform in the periods. Between smooth cutoffs at sites $i,j$ this yields a bound $C e^{-t\,\mathrm{dist}(i,j)}$. Distances use the periodic Euclidean metric.

Differentiate the stationary equation at zero. Each derivative is a finite sum of trees with $H^{-1}$ on each internal edge, $B$ or $B^T$ on the appropriate external legs, and local derivatives of the continuum action at vertices. At each order the unknown term occurs once with coefficient $H$. Inserting the lower-order trees at the other differentiated factors proves the expansion inductively. Insert the smooth partition of unity at the internal vertices. Products and local derivatives have the Sobolev bounds of §3, and their cell supports have uniformly bounded overlap. The product of edge weights bounds $e^{-t T/2}$ times the product of half-rate edge weights, where $T$ is the shortest length of a connected tree joining the external sites, allowing extra vertices. Fixed support radii cost only an order-dependent constant. Rooting the tree at an external site and summing the half-rate weights uses the uniform bound on $\sum_{\substack{j\ \mathrm{mod\ periods}\\\text{lattice sites}}}e^{-t\,\mathrm{dist}(i,j)/2}$ on every periodic lattice. This proves the claimed locality coefficient by coefficient, including antifield vertices. Rigid ghosts carry no site label.

## 5. The four-gluino vertex

Set ghosts and antifields to zero. Let $H$ here denote the full graded fine Hessian including the constant spin and coupling factors, and let $\phi_1=H^{-1}B^T\alpha v$ be the free lift. Write $S_3,S_4$ for the cubic and quartic homogeneous terms of the fine action. Expanding the stationary equation gives $\phi_2=-H^{-1}S'_3(\phi_1)$. Substitution into the action gives the complete fourth-order term at all momenta and colors,

$$
(S_{\rm lat})_4=S_4(\phi_1)
 -\tfrac12\langle S'_3(\phi_1),H^{-1}S'_3(\phi_1)\rangle .
$$

For four external gluinos, put $\psi=2(\not\partial+2P)^{-1}B^\dagger v_\lambda$. The color current $j(\psi)$ is the derivative in $A$ of the cubic gluino interaction with its common $g^{-2}$ stripped off. Its contraction and exchange contribution are

$$
\langle j(\psi),A\rangle=\tfrac12\int\psi^T C\gamma^\mu[A_\mu,\psi],\qquad
\left.(S_{\rm lat})_4\right|_{v_\lambda^4}
  =-\frac1{2g^2}\langle j(\psi),(-\Delta+6P)^{-1}j(\psi)\rangle .
$$

At constant coarse physical fields the fine stationary equations admit a constant solution, because $B$ and $B^\dagger$ preserve constants. Uniqueness in §3 identifies it with the full stationary solution. For constant coarse gluino $\chi$ and coarse potential $v_A$, eliminate the fine gluino first. With $d(A)=\gamma^\mu\operatorname{ad}(A_\mu)$ and $|\Lambda|$ the number of lattice sites, the exact physical action on this germ is

$$
\frac{g^2 S_{\rm lat}}{|\Lambda|}
=\operatorname*{stat}_{A}\left\{
\tfrac12\sum_{\substack{\mu<\nu\\\text{orthonormal two-form components}}}
\|[A_\mu,A_\nu]\|^2+3\|v_A-A\|^2
+\tfrac12\chi^T C\,d(A)(1+d(A)/2)^{-1}\chi\right\}.
$$

Indeed the fine gluino is $(1+d(A)/2)^{-1}\chi$. At $v_A=0$ the degree-two fine gauge field is $-j(\chi)/6$. Thus the four-gluino coefficient per site is $-\langle j(\chi),j(\chi)\rangle/(12g^2)$. In the project's color-major spin basis, the coefficient of the product of Grassmann generators numbered $(2,3,4,5)$ starting at zero is $2/(3g^2)$. Exactly 18 of the 495 ordered degree-four coefficients are nonzero. The current is Grassmann even and the inner product here is extended bilinearly. [Exact exterior-algebra check](joint_bv.py)

The compact-link action with a bilinear gluino has zero bare four-gluino coefficient in its original coordinates. The joint stationary action includes this exchange vertex. [Compact-link quartic calculation](quartic_compatibility.md) · [One-loop calculation for the joint block](joint_one_loop.md)

## 6. Multiple stationary solutions at finite field

Set the coarse gluino to zero. Give the first two coarse gauge components the values $hT_1,hT_2$ with real $h$, taking the remaining components zero. The generators $T_i=-\mathrm i\sigma_i/2$ are orthonormal for the project's color metric. For constant fine components $xT_1,yT_2$ the other Euler derivatives vanish, including variations of nonconstant modes once the two constant equations hold. In units of $|\Lambda|/g^2$ the constrained action is

$$
\tfrac12 x^2y^2+3(x-h)^2+3(y-h)^2,\qquad
xy^2+6(x-h)=0,\quad yx^2+6(y-h)=0 .
$$

Subtracting gives $(x-y)(6-xy)=0$. The vacuum branch has $x=y=r$ with $h=r+r^3/6$. Along the two-amplitude plane the fine Hessian eigenvalues are $6+3r^2$ and $6-r^2$. A coarse displacement $(h+d,h-d)$ has antisymmetric fine response $\partial_d(x-y)/2=6/(6-r^2)$ at $d=0$ on this branch. At $r=\sqrt6$, $h=2\sqrt6$, its full linearized stationary operator has a kernel. Indeed the two-amplitude plane is invariant under the Hessian on constant fluctuations. A differentiable stationary lift continuing this branch in all coarse directions through that point would have to solve the singular response equation with nonzero antisymmetric source.

For $h>2\sqrt6$ there are also two real stationary solutions with $xy=6$ and $x+y=h$. Their action is $3h^2-18$, whereas the symmetric branch has action $r^4/2+r^6/6$. The difference is $(r^2-6)^2(r^2+6)/12$. Even on the symmetric line the Taylor series at the vacuum has finite radius. Lagrange inversion gives

$$
[h^{2n+1}]\,r(h)
=\frac{(-1)^n}{(2n+1)6^n}\binom{3n}{n},\qquad
\lim_{n\to\infty}\left|\frac{[h^{2n+3}]\,r}{[h^{2n+1}]\,r}\right|=\frac98 .
$$

The even coefficients are zero and the radius is $2\sqrt2/3$. Thus a quantum prescription selecting this single fine saddle globally encounters an explicit singular response. The convergent integral for the reduced constant modes instead sums over all real gauge amplitudes. [Algebraic check](joint_bv.py) · [Exact reduced integral](zero_mode_quantum.md)
