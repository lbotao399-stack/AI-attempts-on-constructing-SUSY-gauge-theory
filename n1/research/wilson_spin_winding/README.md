# Spin free energy and low singular values of one Wilson–Majorana gluino

On the periodic compact $SU(2)$ lattice of period $N\ge8$ and volume $V=N^4$, let $Z_1$ be the partition of one adjoint Majorana fermion with antiperiodic time, and $Z_4$ the partition with all four spin axes antiperiodic. Keep the Wilson mass $|m|\le1/2592$, Wilson parameter one and gauge weight $e^{-S_W/g^2}dU$, where $dU$ is product Haar probability and $S_W=4\sum_{p\,\mathrm{plaquettes}}(1-\operatorname{tr}_{\mathbf2}U_p/2)$. Let $0<g\le1$. The [full-current comparison, Eq. (14)](../wilson_temporal_clover_sources/README.md#7-a-weaker-spin-free-energy-hypothesis-for-the-separated-full-current) gives a separated current bound whenever $\log(Z_4/Z_1)\le C N$.

**Finite-coupling result.** With $[-m]_+=\max(0,-m)$ and a constant $C$ independent of $N,m,g$,
$$
0\le\log\frac{Z_4(m)}{Z_1(m)}
\le C\left[1+V[-m]_+
+\min\{N^2,(1+g^2V)\log N\}\right]. \tag{1}
$$
In particular $g^2\le A/(N^3\log N)$ and $m\ge-B/N^3$, for fixed $A,B\ge0$, suffice for the full-current estimate in the original thermal theory. At nonnegative bare mass the all-coupling cost is at most $C N^2$. The running interacting critical mass and the four renormalized global-ghost identities remain open.

## 1. An exactly common upper weight for all spin structures

Write $D=D_W(m)$ for the Wilson matrix. Its $12V$ singular values are the eigenvalues of $(D^\dagger D)^{1/2}$ with multiplicity. They lie in $[0,M]$ with $M=16$. For an odd integer $n$ and integer $k\ge2$, set
$$
 q(t)=\left(\frac{\sin(n\arcsin t)}{nt}\right)^{2k},\qquad
 p(t)=-\int_t^1\frac{1-q(v)}{v}\,dv,\quad 0\le t\le1 ,
$$
using $q(0)=1$. The sine multiple-angle formula makes $q$ an even polynomial of degree $2k(n-1)$. Removing its constant term before integration makes $p$ an even polynomial of at most the same degree. The geometric sum for $\sin(nu)/\sin u$ gives $0\le q(t)\le\min(1,(nt)^{-2k})$. Consequently $p(t)\le0$ and $p(t)-\log t=\int_t^1q(v)\,dv/v$ at $t>0$.

For $k(n-1)<N$ define the positive compact weight
$$
 W=M^{6V}\exp\!\left(\frac12\operatorname{Tr}p\big((D^\dagger D)^{1/2}/M\big)\right).
$$
Its trace polynomial in $D^\dagger D$ has degree at most $k(n-1)$. In one factor $D^\dagger D$ a double forward hop along the same axis has spin coefficient $(1+\gamma_\mu)(1-\gamma_\mu)/4=0$. The double backward hop also vanishes. Every surviving summand displaces a path by at most one in each individual axis. Every closed walk contributing to the trace of degree less than $N$ has zero winding in every axis. The spin sign cancels on each such walk with its compact transport and spin factor in their original order. Thus $W$ is exactly the same function of the links at all sixteen spin structures.

For the oriented Pfaffian $P=\operatorname{Pf}(CD)/\operatorname{Pf}(C)$, unitarity of the charge matrix $C$ gives $|P|=(\prod_{\sigma\,\mathrm{singular\ values}}\sigma)^{1/2}$. Thus $W\ge|P|$ at every spin including kernels. Write $Z_{\rm abs,1}=\int |P_1|e^{-S_W/g^2}dU$ and let $\mathbb E_W$ be expectation with density proportional to $W e^{-S_W/g^2}$. In the **original thermal spin**, denote the count of singular values at most $Mt$ by $F_1(t)$. At a kernel the logarithmic excess is infinite. Summing the scalar identity above and using Tonelli gives
$$
 \mathbb E_W\log(W/|P_1|)
 =\tfrac12\int_0^1q(t)\,\mathbb E_W F_1(t)\,\frac{dt}{t}.
$$
The normalized average of $|P_1|/W$ in this positive measure is $Z_{\rm abs,1}/\int W e^{-S_W/g^2}dU$. Jensen and $Z_4\le\int W e^{-S_W/g^2}dU$ therefore yield
$$
0\le\log\frac{Z_4}{Z_1}\le\log\frac{Z_{\rm abs,1}}{Z_1}
+\tfrac12\int_0^1q(t)\,\mathbb E_W F_1(t)\,\frac{dt}{t}. \tag{2}
$$
The lower bound follows by successive parity-to-ordinary trace comparisons along each flipped axis, retaining thermal positivity in the original time direction. [Transfer and orientation check](operator_review.md)

If $\mathbb E_W F_1(t)\le A Vt^3+B(Nt)^\gamma$ for $0<t\le1$, $0<\gamma<2k$, choose the largest odd $n$ with $k(n-1)<N$. For $0<d<2k$,
$$
 \int_0^1 q(t)t^{d-1}dt\le n^{-d}\big(d^{-1}+(2k-d)^{-1}\big).
$$
Thus a cubic count costs at most $C N$, and the second term costs at most a constant. Only the original spin count and its original average sign enter (2). The required integrated count and order-$N$ sign bound remain open on the interacting critical trajectory. Section 5 proves that an all-threshold version in part of the negative-mass region requires $0<\gamma\le1$.

Craig reconstructs the chiral measure on admissible gauge fields. Witten's treatment of zero modes specifies correlation functions with enough insertions to saturate the kernel. Here the physical measure is the Wilson–Majorana integral on all compact links. Equation (2) retains its oriented vacuum, and the inherited full-current numerators are complementary Grassmann minors through a kernel. The global SUSY Ward identities are an additional requirement of this construction. [Craig, §§2–4](https://arxiv.org/html/2610.09093v1) · [Witten, §2.3](https://arxiv.org/html/2611.05051v1#S2.SS3)

## 2. A configurationwise spectral count with the Wilson action

For each gauge field, mass in the stated interval and spin structure,
$$
 \#\{\sigma(D)\le x\}\le C(1+V x^4+S_W),\qquad x\ge0 . \tag{3}
$$
For its proof let $T_\mu$ be the unitary forward covariant shift, including the seam. Write $G_\mu=I-T_\mu$, $w_\mu=G_\mu^\dagger G_\mu/2$, $d_\mu=(T_\mu-T_\mu^\dagger)/2$, $K=\sum_{\mu\,\mathrm{axes}}w_\mu$ and $D=m+K+\sum_{\mu\,\mathrm{axes}}\gamma_\mu d_\mu$ in the Euclidean Hermitian Clifford frame. The same-axis terms give $w_\mu^2-d_\mu^2=2w_\mu$. For each pair $\mu<\nu$ the remaining contribution to $D^\dagger D$ is
$$
 \{w_\mu,w_\nu\}+\gamma_\nu[w_\mu,d_\nu]
 +\gamma_\mu[w_\nu,d_\mu]-\gamma_\mu\gamma_\nu[d_\mu,d_\nu].
$$
Here braces denote the sum of the two orders, brackets their difference. In the first term use
$$
 w_\mu w_\nu=\tfrac12G_\mu^\dagger w_\nu G_\mu
              +\tfrac12G_\mu^\dagger[G_\mu,w_\nu].
$$
Adding its adjoint gives a positive first term. Each error contains a commutator of two directed shifts in different axes. Its two paths to the same endpoint differ by one adjoint plaquette. Taking matrix norms, and using $2uv\le u^2+v^2$ on the two external row norms, bounds the absolute error form by multiplication by
$J(x)=C\sum_{p:\,\mathrm{dist}(p,x)\le4}\|I-\mathrm{Ad}(U_p)\|$, where the sum is over nearby plaquettes at graph distance at most four from the site. Transports outside the commutator have unit norm and the stencil has bounded multiplicity. Therefore
$$
 D^\dagger D\ge m^2+2(1+m)K-J,\qquad
 \sum_{y\,\mathrm{sites}}J(y)^2\le C S_W . \tag{4}
$$
The last inequality follows from $\|I-\mathrm{Ad}(U_p)\|^2=4\sin^2\theta\le8(1-\cos\theta)$ for fundamental eigenvalues $e^{\pm i\theta}$.

Here is the counting inequality needed in (4). Put $A=K+N^{-2}I$ on site, spin and adjoint color. Its spectral projector below energy $s$ has diagonal block norm at most $C s^2$, uniformly in links. Below $N^{-2}$ it vanishes. Otherwise majorize it by $e\exp(-A/s)$ and expand the covariant heat kernel into shift paths. Taking the norm of each transport bounds its diagonal by the periodic scalar return kernel. Its one-axis Fourier sum divided by $N$ is at most $C(N^{-1}+\sqrt{s})$ by $1-\cos p\ge c p^2$ on the centered zone and the Gaussian integral test. Multiply the four sums. The same conclusion for $s\ge1$ follows from the identity bound. Integration against $1/s$ by parts now yields
$$
 \left\|\big(A^{-1}{\bf1}_{A\le s}\big)_{yy}\right\|\le C s .
$$

For a nonnegative scalar multiplication $L(y)$ the number of nonpositive eigenvalues of $A-L$ is at most $C\sum_{y\,\mathrm{sites}}L(y)^2$. Indeed conjugate by $A^{-1/2}$ and count singular values at least one of $L^{1/2}A^{-1/2}$. Split rows by the spectral projections of $L$ on $[2^l,2^{l+1})$ and columns by those of $A$ on $[2^j,2^{j+1})$. Blocks with fixed $l-j$ have orthogonal inputs and outputs, so their sum has norm at most $2^{(l-j+1)/2}$. Summing $l-j<-h$ for a fixed sufficiently large integer $h$ costs less than $1/2$. The remaining Hilbert–Schmidt norm squared is the sum of the corresponding squared block norms. For each row $l$ its columns have $A<2^{l+h+1}$; the preceding diagonal estimate bounds the squared norm by $C2^l\sum_{y:\,2^l\le L(y)<2^{l+1}}L(y)$, including the fixed fiber dimension. Sum over the levels. Each singular value at least one of the full matrix needs one at least $1/2$ of the remainder by min–max, proving the count. Zero rows contribute nothing.

Apply this calculation to $L=N^{-2}+(J+x^2)/(2(1+m))$ using (4) and min–max. Since $VN^{-4}=1$, the result is (3). At $m\ge0$ a second count follows without the plaquette term. On a singular subspace below $x$, $\langle v,(K+m)v\rangle=\operatorname{Re}\langle v,Dv\rangle\le x\|v\|^2$. Hence by the diagonal projector estimate for $A$,
$$
 \#\{\sigma(D)\le x\}\le C(1+Vx^2),\qquad \sigma(D)\ge m . \tag{5}
$$

## 3. Integration in the actual thermal theory

Use $k=3$ in §1. The [canonical transfer comparison and pure partition bound, §§2–3 and 7](../wilson_temporal_clover_sources/README.md) give $Z_1\ge c^V Z_{\rm g}(g)$ and $Z_{\rm g}(\sqrt2g)/Z_{\rm g}(g)\le 2^{9V}$, where $Z_{\rm g}$ is the Wilson integral without the gluino. Since $W\le M^{6V}$ and its partition dominates $Z_1$, Jensen gives
$$
 \frac{\mathbb E_W S_W}{2g^2}\le
 \log\mathbb E_W e^{S_W/(2g^2)}\le C V . \tag{6}
$$
The lower comparison uses positivity of the physical transfer. It does not require a pointwise sign in the spacetime integral.

First take mass $m'=\max(m,N^{-4})$. Then $N^{-4}\le m'\le1/2592$ and the Pfaffian has positive orientation on every gauge field, by accretivity and continuity from positive large mass. The integral in (2) starts at $t=m'/M$. The constant term from (5) costs $C\log N$, and its $Vt^2$ term costs $CVn^{-2}\le CN^2$. Alternatively (3) and (6) bound the constant term by $C(1+g^2V)\log N$ and its $Vt^4$ term by $CVn^{-4}\le C$. Here $n$ is comparable to $N$ with absolute factors, also at $N=8$. Finally in either of the two thermal partitions the mass comparison of [Eq. (5)](../wilson_temporal_clover_sources/README.md#2-domination-of-the-physical-source-polynomial-by-a-displaced-mass) gives
$$
 1\le Z_s(m')/Z_s(m)\le
 (1+(m'-m)/(1+m))^{6V},\qquad s\in\{1,4\}.
$$
The lower bound is the same Fock-space order on the spatial Wilson matrix. Apply the lower bound at spin four and the upper bound at spin one. This proves (1) including signed original masses. In particular, writing $S(x)$ for a component of the full physical current and $O(y)$ for the curvature–gluino probe of the source theorem, Eq. (14) there yields
$$
 \sup_{\substack{N\ge8,\;4\le d_t\le N-4\\
            g^2\le A/(N^3\log N),\ m\ge-B/N^3}}
 g^{-2}\big|\langle S(x)O(y)\rangle_m\big|\le C_{A,B}
$$
within the stated mass and coupling interval. Here $d_t$ is forward separation in lattice time. This joint limit approaches weak coupling substantially faster than logarithmic running. For $m=0$ there is a genuine obstruction to replacing the annealed cubic count in (2) by a configurationwise one. The [explicit compact flux field](flux_review.md) gives at least $N^2$ singular values below $C/N$ for $N=L^2$. At that scale the proposed cubic count would give at most $C' N$. The field's Wilson action is $8N^4(1-\cos(2\pi/L^2))$. The construction tests the count itself; its probability in the interacting integral requires a separate estimate. [Independent finite-coupling proof check](count_review.md)

## 4. The first spin-dependent interaction coefficient

For one flip write $Z_A,Z_P$ for its antiperiodic and periodic endpoint partitions, retaining at least one transverse antiperiodic spin. Define $R_N(m)=\lim_{g\downarrow0}Z_A/Z_P$ with $N$ fixed. The Haar integral's logarithmic residue at the central flats gives
$$
 R_N(m)=\prod_{k\,\mathrm{transverse\ momenta}}\coth^6(NE/2),\qquad
 2b\cosh E=b^2+1+\sum_{i\,\mathrm{transverse\ axes}}\sin^2 k_i,\quad
 b=1+m+\sum_{i\,\mathrm{transverse\ axes}}(1-\cos k_i).
$$
Here the momentum grid includes the inherited spin signs. The power six includes all three adjoint colors and the Majorana square root. The [direct calculation](flat_review.md) proves $0<\log R_N\le C e^{-cN|m|}$, gives its continuum limit at $m=z/N$ and computes the positive finite-spacing correction when the free pole mass is matched.

The regular flat orbits supply the next coefficient in the *compact integral*. In the following formula $\alpha$ are the four adjoint holonomy angles, $\theta_A,\theta_P$ the spin angles, $X_\theta(\alpha)$ the Pfaffian on that flat divided by its central value, and $G_N(\alpha)=N^2\det\Delta_N(\alpha)/\det'\Delta_N(0)$ the twisted scalar Laplacian determinant with the untwisted zero mode omitted in the denominator. The [coefficient calculation](interaction_review.md) proves
$$
 \lim_{g\downarrow0}\log(1/g)\log\frac{Z_A}{R_N(m)Z_P}
 =\frac1{\pi^2}\int_{[-\pi,\pi)^4}
 \frac{X_{\theta_A}(\alpha)-X_{\theta_P}(\alpha)}{G_N(\alpha)^2}\,d^4\alpha .
$$
The integrand has absolute bound $C|\alpha|^{-2}e^{-cN|m|}$, integrable over four angles. The coefficient therefore has a convergent continuum integral at $m=z/N$. The remainder for simultaneous $g^2=K_0/\log N$, $K_0>0$ fixed, is open. The signed changes of spin, or either of these ordered coefficients, alone do not establish the global-SUSY master equation.

## 5. The two ends of the small-singular-value integral

There is an unconditional lower cutoff for the estimates *required* in (2). For each fixed $0<s<1/4$, there is $C_s$ independent of the period, mass and coupling such that
$$
 \mathbb P_W\{\sigma_{\min}(D_1)\le Mt\}
 \le C_s^V g^{-9V-3}t^s,\qquad 0<t\le1 . \tag{7}
$$
Indeed the [single-link Majorana expansion](../wilson_compact_ward_root/README.md#4-a-simultaneous-bound-at-the-signed-mass-boundary) writes $P_1$ as a polynomial of degree at most four in each separate fundamental quaternion. For one projected bilinear the Grassmann expansion contains minors of the adjoint rotation of orders zero through three. Order two gives signed matrix entries by orthogonality and determinant one, and order three gives one. There are two spin copies on each link, giving at most degree two in the adjoint rotation and four in its quaternion. This argument for every link simultaneously follows by expanding the product of the separate link exponentials before Grassmann integration.

In the unweighted negative moment the integrand depends on a link only through its adjoint rotation. Push its Haar probability to $SO(3)$ and use Euler rotations $R_z(\alpha)R_y(\theta)R_z(\beta)$. The density $\sin\theta/(8\pi^2)$ on $0\le\theta\le\pi$ is bounded by a fixed multiple of product circle probability, extending a nonnegative integrand to three full circles. Setting all three angles to zero gives the identity rotation. Each entry has trigonometric degree at most one in each angle, so the Pfaffian has degree at most two in that angle. For a one-angle restriction $F$ with $F(0)\ne0$, multiply by $e^{2i\theta}$ and factor the resulting polynomial in $e^{i\theta}$ into at most four linear factors. For a root $u$,
$$
 \int_0^{2\pi}\left|\frac{1-u}{e^{i\theta}-u}\right|^{4s}
 \frac{d\theta}{2\pi}\le C_s .
$$
For $|u|<1/2$ or $|u|>2$ the quotient is bounded. In the remaining annulus, $|e^{i\theta}-u|^2=(1-|u|)^2+2|u|(1-\cos(\theta-\arg u))$ gives an integrable majorant by $4s<1$. Hölder with four factors (padding by ones) bounds the integral of $|F|^{-s}$ by $C_s|F(0)|^{-s}$. At $F(0)=0$ take the extended bound with infinite right side. Iterate over the three angles and the $4V$ links by Tonelli to get $\int |P_1|^{-s}dU\le C_s^{V}|P_1(1)|^{-s}$.

At the trivial connection the positive central Pfaffian is the product over momenta of the *third* power of $(m+\sum_{\mu\,\mathrm{axes}}(1-\cos p_\mu))^2+\sum_{\mu\,\mathrm{axes}}\sin^2 p_\mu$. This scalar is bounded below by $c\min(1,|p|^2)$ uniformly in the chosen mass interval, by the sine bound near zero and compactness off zero (at a doubler the Wilson term is at least two before the mass shift). The thermal grid is separated from zero by $\pi/N$; for $r\ge\pi/N$ it contains at most $C V r^4$ points in a centered ball of radius $r\le1$. Integrating this count against $dr/r$ bounds the negative log of the product by $CV$. The scalar factor and heat scale $M$ therefore introduce at most $C_s^V$.

For the pure partition, set a rooted spanning tree to the identity by successive Haar changes of variables. Each non-tree link remains independently Haar conditional on the tree, and the $V-1$ tree variables integrate to one by gauge invariance. Restrict the $3V+1$ remaining fundamental links to balls of radius proportional to $g$ about the identity. There $S_W\le C Vg^2$, so $Z_{\rm g}\ge c^V g^{9V+3}$. The partition of $W$ dominates $c^V Z_{\rm g}$; its numerator weight is bounded by $M^{6V}$. Since $CD_1$ is skew and $C$ is unitary, singular values occur in pairs. Thus $\sigma_{\min}\le Mt$ implies $|P_1|\le M^{6V}t$. Integrating the inverse-power bound and using Markov proves (7). In particular kernels have zero Haar probability even at the signed masses where there are explicit kernel configurations.

Choose $C_s\ge 2$ in (7) and $t_0=((2C_s)^V g^{-9V-3})^{-1/s}$. Then
$$
 \tfrac12\int_0^{t_0}q(t)\,\mathbb E_W F_1(t)\,\frac{dt}{t}
 \le 6V\,C_s^V g^{-9V-3}t_0^s/s=6V\,2^{-V}/s .
$$
Consequently a sufficient count on $[t_0,1]$ gives the same order-$N$ conclusion in (2) without any estimate below $t_0$. For an all-threshold bound, linear small-value tails can occur in the signed-mass domain. The [flux and inertia argument](flux_review.md#a-lower-bound-for-the-positive-majorant-at-arbitrarily-small-threshold) proves $\mathbb E_W F_1(t)\ge c_{N,g,m}t$ there, with positive cutoff-dependent coefficient. In particular a cubic term plus $(Nt)^\gamma$ for $\gamma>1$ cannot hold all the way to zero at those masses. The integrated criterion (2) accommodates this tail.
