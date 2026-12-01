# Injectivity of the infinite-volume physical time transfer at fixed spacing

Fix $\beta=4/g^2\ge4$, $|m|\le1/2592$ and positive spatial and temporal lattice spacings. Take infinite Euclidean time first in each periodic spatial box, using the equal-weight mixture on its top physical transfer eigenspace. Then take any common increasing-volume subsequence giving the integer-time correlations of the bounded physical algebra of [the original source theorem, §§6–7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md). This algebra is the gauge-invariant part of the operator-norm completion of continuous functions of finite sets of spatial links and canonical creation and annihilation operators on finite sets of sites. Time-zero words are included. On its reconstructed physical Hilbert space the positive one-step time transfer is injective.

**Spatial polynomials between kinetic factors.** Write $B=vF$ for the positive spatial Wilson factor times the canonical Fock density, $K$ for the kinetic convolution, $G=B^{1/2}K^{1/2}$, $T=G^\dagger G$ and $\tau=\|T\|_{\rm phys}$. The source theorem uses the spatially centered contraction $V=GG^\dagger/\tau$. Both $G$ and $G^\dagger$ are injective on each finite-volume physical space, by strict positivity of $B$ and the Wilson coefficients of $K$. For a gauge-invariant finite polynomial $D$ in spatial link matrix entries and canonical fermion operators, let $P_j$ project onto the event that the maximum doubled label on its finite link support is $j$. With empty link support the kinetic factors commute with $D$. Otherwise
$$
 \big\|K^{-1/2}D K^{1/2} P_j\big\|
 \le C_D(1+j)^{b_D}.
 \tag{40}
$$
A single link factor of doubled spin $d$ takes an input label $l$ only to $l'$ satisfying $|l-l'|\le d$, by Clebsch–Gordan decomposition. The ratios $\lambda_l/\lambda_{l'}$ from the two kinetic factors are bounded by a fixed power of $1+j$, by the adjacent Bessel ratio bound preceding (26). All unmarked links cancel exactly. For clarity, decompose each polynomial term by the vector of label differences on its finite support. There are only a fixed number of vectors. For a fixed vector, distinct input assignments have orthogonal output assignments, and the norm of each block of $D$ is at most $\|D\|$. This proves (40) on the finite-representation core and gives the stated bounded extension on each $P_j$. The constants here and below may depend on the fixed coupling, mass and local observable.

In operator norm the [repeated mark estimate (29)](screening.md) yields
$$
 \|P_j(T/\tau)^{1/2}\|^2\le C_D e^{-cu_j}
 \qquad(j\ge A\beta).
$$
The maximum event is covered by one label-$j$ event per support link. Combine this estimate with (40) and sum $j$, using $u_j\ge c j\log(j/\beta)$ above a fixed multiple of $\beta$. The result, uniform in spatial volume, is
$$
 \big\|K^{-1/2}D K^{1/2}\,G^\dagger/\sqrt\tau\big\|\le C_D .
 \tag{41}
$$
Indeed the polar decomposition of $G^\dagger/\sqrt\tau$ has left factor $(T/\tau)^{1/2}$. To check the inverse domain, take finite partial sums over input labels. The preimages under $K^{1/2}$ are norm Cauchy by the summable bound. Applying bounded $K^{1/2}$ to their limit gives $D K^{1/2}G^\dagger/\sqrt\tau$ since the label projections increase to the identity. This proves (41) for the actual inverse on its domain.

**Approximating time-zero sources.** For every $A$ in a dense local physical time-zero algebra and any $\eta>0$, choose a fixed gauge-invariant polynomial $D$ such that
$$
 \|A-B^{1/2}D B^{-1/2}\|\le\eta
 \tag{42}
$$
uniformly on sufficiently large spatial tori. Here is the approximation argument. Start with a finite sum of local CAR monomials times finite-link continuous coefficients and project to gauge invariants by Haar averaging. Continuous coefficients on the compact link product are uniform limits of matrix polynomials. The scalar spatial multiplication $v$ drops out of conjugation. On each linear CAR row, conjugation by $F^{1/2}$ and its inverse acts by the two inverse matrices on the doubled one-particle space in [the source locality proof, (2), (12)–(14)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/wilson_source_locality.md). Both have volume-uniform norms. That proof supplies approximants to each inverse-conjugated row, with finite range, polynomial link coefficients and arbitrarily small uniform Euclidean row error. Conjugating the approximant forward multiplies that error by at most the forward one-particle norm times the CAR row bound. Take products of these finite approximants in the original operator order and telescope; the number of rows is fixed. Haar averaging the resulting $D$ preserves the estimate because $B$ is gauge invariant. The average is still a finite matrix polynomial, since gauge acts at finitely many endpoints in finite representations. This proves (42) and avoids any many-body conjugation bound uniform in the number of sites.

Put $A_D=B^{1/2}D B^{-1/2}$. The exact finite-box factorization is
$$
 A_D V=(G/\sqrt\tau)\,[K^{-1/2}D K^{1/2}]\,(G^\dagger/\sqrt\tau).
$$
The polar decomposition $G/\sqrt\tau=V^{1/2}U$ and (41) bound $\|V^{-1/2} A_D V\|\le C_D$ uniformly in the box. Thus for $0<t<1$ and the spectral projection of $V$ on $[0,t]$,
$$
 \|\mathbf1_{[0,t]}(V) A V\|\le\eta+C_D\sqrt t.
 \tag{43}
$$

**Passing to the ground-state subsequence.** For a ground vector $\Omega$ of norm one, an ordered physical word starting at time zero gives a vector $A V y$ with $\|y\|$ bounded by the product of the remaining insertion norms. Combine any consecutive operators occurring at the same time into one operator; when the insertion is a coincident Grassmann polynomial, first use its complete coherent map. If the word ends at the first slice, use $V\Omega=\Omega$. A positive initial time supplies additional contractions. Equation (43) is uniform over the finite ground eigenspace, so it holds for the squared norm averaged in the specified ground mixture. Finite linear combinations obey the triangle inequality in the corresponding direct-sum Hilbert space.

For each such limiting word vector the finite-volume spectral measures on $[0,1]$ converge weakly: their integer moments, including order zero, are exactly the reflected ground word correlations with an inserted integer time gap, and polynomials are uniformly dense on $[0,1]$. Their limit is the spectral measure of the one-step contraction constructed in §7 of the source theorem. To bound its atom at zero, integrate a continuous cutoff equal to one at zero and supported in $[0,t]$. Apply (43) to its finite-box integral, then first take the volume subsequence, next $t\downarrow0$ at fixed $D$, and finally $\eta\downarrow0$. The atom is zero. Approximating bounded insertions in norm and telescoping their products extends this to the whole completed physical source algebra. Those vectors span a dense subspace of its physical Hilbert space. Its bounded spectral projection onto zero therefore vanishes.

Writing the limiting transfer again as $V$, and $a_t>0$ for the original temporal spacing, spectral calculus now gives the nonnegative selfadjoint Hamiltonian
$$
 H=-a_t^{-1}\log V,\qquad e^{-a_t H}=V .
 \tag{44}
$$
Its domain consists of vectors whose spectral measures integrate $|\log x|^2$ on $(0,1]$. It is dense by truncation to $[1/k,1]$. For each physical vector the squared norm of $(e^{-itH}-1)$ applied to it tends to zero by bounded convergence of the spectral integral. This supplies strongly continuous unitary real-time evolution on the entire stated fixed-spacing Hilbert space. The vacuum is fixed. The argument establishes neither preservation of the spatial quasilocal algebra by this unitary group nor a space-time locality estimate. The continuum limit, renormalized supersymmetry and its global-ghost master equation remain open.

[Independent spectral and time-zero audit](time_review.md) · [Independent source and domain check](two_ghost_review.md) · [Finite spectral replay](verify_static.py)

## Real-time correlations on the same spatial subsequence

The finite-box real-time ground correlations of any finite list of bounded physical slice operators converge to those of (44), uniformly for the real time differences in compact sets. More generally the same statement holds for insertions of $e^{-zH}$ in any of the intervening intervals, with complex $z$ in compact subsets of the closed right half-plane.

Indeed on $0<x\le1$ the spectral multiplier of this insertion is $x^{z/a_t}$, of modulus at most one. For an ordinary Euclidean word vector and its box representatives the mass near zero can be made arbitrarily small by (43); the statement extends to finite linear combinations and to the ground mixture. Multiply the multiplier by a continuous cutoff zero on $[0,t/2]$ and one on $[t,1]$. On the chosen compact set of $z$ the resulting functions of $x$ are jointly continuous on $[0,1]$. Their Bernstein polynomials in $x$ therefore converge uniformly in both variables, with continuous bounded coefficients in $z$. Acting on the chosen vectors, each spectral multiplier is thus approximated in norm by a polynomial in the one-step transfer, uniformly on that parameter set and along the subsequence. The same argument holds for the limiting word vectors.

Starting from the ground vector, replace the propagation factors from right to left. At the next step the approximant is a finite sum of integer-time Euclidean word vectors with coefficients uniformly bounded in all preceding time parameters. Apply the previous estimate to this finite list, then use boundedness of the next slice operator to propagate the norm error. The final scalar approximant consists of finitely many integer-time correlations, already convergent on the original subsequence. The finite number of substitutions and operator-norm approximation of the observables prove the assertion, including the boundary values $z=it$. This identifies the limiting real-time correlators with the limits of the finite-volume dynamics.

**A common Hamiltonian core.** Let the dense space of finite linear combinations of physical Euclidean word vectors be translated forward by one time step, giving vectors $Vw$. For every integer $n\ge1$,
$$
 \|H^n V\|\le\sup_{E\ge0} E^n e^{-a_t E}
       =\left(\frac{n}{e a_t}\right)^n .
$$
These translated words form a core for every $H^n$. For a vector in the domain of $H^n$, truncate its spectral measure to $E\le k$; the truncations converge in graph norm. Each truncation is $V$ applied to the finite-norm vector obtained by multiplying that energy band by $e^{a_t E}$. Approximate that vector by Euclidean word vectors. Both $V$ and $H^n V$ are bounded, giving convergence in the required graph norm. This defines a common dense domain for the time generator and its powers. Supercharges on this domain remain to be constructed.

## Excitations created on one spatial square

On a fixed elementary spatial square write $e^{\pm i\theta}$ for the fundamental eigenvalues of its holonomy and $f_l=\cos(l\theta)$ for its bounded time-zero observable. For each $0<\epsilon<1$ and every integer $l\ge A_\epsilon\beta$,
$$
 \frac{\|G^\dagger f_l G\|_{\rm phys}}{\tau}
 \le \exp[-(1-\epsilon)l\log(l/\beta)] .
 \tag{45}
$$
This bound is uniform in volume, signed mass and $\beta\ge4$.

Fix one edge of the square, detach its spatial fermion hops and its four incident spatial Wilson plaquette weights, and denote the resulting slice multiplication by $B_0=v_0F_0$. It is independent of that link. With $G_0=B_0^{1/2}K^{1/2}$, the full marked operator is exactly
$$
 G^\dagger f_l G=G_0^\dagger f_l
       (v/v_0)F_0^{-1/2}F F_0^{-1/2}G_0 .
$$
The relative Fock multiplier here has norm at most $e^C$ by [the one-bond comparison](tube_review.md). Its dependence on the chosen link has bounded Peter–Weyl degree. To see this use the [coherent integral (4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md): restoring the two oriented hops adds a quadratic Grassmann polynomial involving only the $24$ generators at the two spatial sites. The term of order thirteen in its exponential vanishes. Each term of order at most twelve is a product of at most twelve spin-one adjoint link matrices, so its largest doubled spin is at most $24$. Multiplication by $F_0^{-1/2}$ on either side does not change this degree.

Write $x_p$ for the half-trace of each incident plaquette. The term of order $k$ in $v/v_0=e^{-4\beta}\exp(\beta\sum_{p\ni e}x_p)$ has operator norm at most $e^{-4\beta}(4\beta)^k/k!$ and doubled degree at most $k$ in the selected link. Denote its label projectors by $P_i$. As a function of that link, $2 f_l=\chi_{l/2}-\chi_{(l-2)/2}$ on the full square holonomy for $l\ge2$. The character at either spin is a sum of matrix entries of precisely that spin in the selected link. Haar orthogonality and Clebsch–Gordan therefore annihilate the block from $P_j$ to $P_i$ unless $l\le i+j+k+26$.

The form comparison gives $\|G_0P_j\|^2/\tau\le e^{C\beta}\|P_jTP_j\|/\tau$ on the invariant subspace. By (31) in operator norm its square root is at most $e^{C'\beta}(C'\beta)^j/j!$: at $j\ge A\beta$ use the sharp upper bound with coefficient strictly larger than two, and at smaller $j$ enlarge $C'$. For $t\ge1$ multiply each admissible term in the block expansion by the majorant $t^{i+j+k+26-l}$. The sums over the two endpoint labels and the gauge Taylor order are absolutely norm convergent, giving
$$
 \frac{\|G^\dagger f_l G\|}{\tau}\le t^{26-l}\exp(C\beta t).
$$
Indeed $G_0$ commutes with the selected label projectors, and the Taylor multipliers and complete relative Fock factor are gauge invariant before taking operator norms. Taking $t=(l-26)/(C\beta)$ for sufficiently large $l/\beta$ proves (45).

For each spatially centered physical ground vector $\Omega'$ choose a normalized kinetic-centered ground vector $\Omega$ with $\Omega'=G\Omega/\sqrt\tau$. Then $\|V^{1/2}f_l\Omega'\|\le\|G^\dagger f_l G\|/\tau$, and $|\langle\Omega',f_l\Omega'\rangle|$ has the same bound. Since $f_l^2=(1+f_{2l})/2$, the squared norm of the created vector converges uniformly to $1/2$ as $l/\beta\to\infty$. The same estimates hold for ground mixtures and for the limiting physical vacuum at fixed spacing, by the convergence of its zeroth and first time moments.

In particular, for $0<\epsilon<1$ and $l\ge A_\epsilon\beta$, the normalized vector created by $f_l$ has spectral probability at most $C_\epsilon e^{-(\epsilon/2)l\log(l/\beta)}$ in the energy window
$$
 0\le a_t E\le (2-\epsilon)l\log(l/\beta).
 \tag{46}
$$
Use $\mathbf1_{[0,E]}(H)\le e^{a_t E}V$, (45) with exponent $1-\epsilon/4$, and the lower bound just proved for the squared norm. Thus the Hamiltonian in (44) is unbounded above in every such infinite-volume vacuum representation. The observables creating these excitations are supported on the same four links for every $l$. This is a high-energy spectral statement at the regulator; it gives no continuum mass gap or interaction witness.

[Independent excitation estimate](square_review.md)

### The energy of the square harmonic

In fact the energy of the normalized square excitation concentrates at coefficient four. For each $0<\epsilon<1$, $l\ge A_\epsilon\beta$ and $a_t$ the fixed temporal spacing, the probability outside
$$
 (4-\epsilon)l\log(l/\beta)<a_t E<(4+\epsilon)l\log(l/\beta)
 \tag{47}
$$
is at most $C_\epsilon e^{-c_\epsilon l\log(l/\beta)}$.

For the lower end of this window let $\psi$ be any unit physical vector with $a_t H\le(4-\epsilon)l\log(l/\beta)$ in a finite spatial box, meaning that its spectral measure is supported there. Put $\phi_\psi=B_0^{1/2}B^{-1/2}\psi$. The two-sided form comparison gives $\|\phi_\psi\|\le e^{C\beta}$. On this spectral band one can write $\psi=Gz/\sqrt\tau$ with $\|z\|\le\exp[(2-\epsilon/2)l\log(l/\beta)]$ by polar decomposition. Hence $\phi_\psi=G_0 z/\sqrt\tau$. For a spatial ground vector $\Omega'=G\Omega/\sqrt\tau$ one instead has $\phi_{\Omega'}=G_0\Omega/\sqrt\tau$ with unit input.

Choose $0<\delta<\epsilon/16$. On the selected link the projection of $\phi_\psi$ to labels $i\ge(1-\delta)l$ has norm at most $C_\epsilon e^{-c_\epsilon l\log(l/\beta)}$. Indeed $G_0$ commutes with the projection, its norm there is bounded by $e^{C\beta}\sqrt\tau$ times the square root of the sum of the repeated ratios in (31), and the negative leading logarithm of that square root is at least $(2-o(1))(1-\delta)l\log(l/\beta)$. This pays the displayed bound for $\|z\|$ with a strict margin. Equivalently fix a coefficient smaller than two sufficiently close to it in (31), sum the resulting geometric tail, and enlarge $A_\epsilon$.

The overlap is $\langle\phi_\psi, f_l (v/v_0)F_0^{-1/2}F F_0^{-1/2}\phi_{\Omega'}\rangle$. On the remaining $i<(1-\delta)l$ use the uniform bound $e^{C\beta}$ for $\|\phi_\psi\|$, independent of the spectral band. The part of $\phi_{\Omega'}$ with $j>\delta l/3$ costs $C_\epsilon e^{-c_\epsilon l\log(l/\beta)}$ by the same repeated estimate with unit input. The magnetic Taylor terms of degree $k>\delta l/3$ obey this bound by the factorial remainder. The low $i,j,k$ block is exactly zero by $i+j+k+26<l$ for large enough $l$. All prefactors $e^{C\beta}$ are absorbed in the strict exponent margins. Taking the supremum over $\psi$ proves the lower-energy tail.

For the upper end, $f_l$ commutes with $B$. On the physical ground vector the inverse half-step has norm
$$
 \|V^{-1/2}f_l\Omega'\|=\|K^{-1/2} f_l K^{1/2}\Omega\|.
$$
On the shell where the largest of the four square labels equals $j$, multiplication by $f_l$ changes each of those labels by at most $l$. Splitting into at most $(2l+1)^4$ shift vectors as in (40) bounds the weighted multiplication norm by
$$
 (2l+1)^4[1+2(j+l+1)/\beta]^{2l}
 \le (2l+1)^4[1+2(l+1)/\beta]^{2l}e^{2j}.
$$
The norm of the shell component of $\Omega$ is at most $4e^{C\beta}(C\beta)^j/j!$, by the four one-bond repeated estimates and the ground eigenvector relation. Sum absolutely in $j$ to justify the inverse domain as in (41). Squaring the result gives $\|V^{-1/2} f_l\Omega'\|^2\le\exp[(4+\epsilon/2)l\log(l/\beta)]$ after enlarging $A_\epsilon$. The spectral Markov inequality at the upper end of (47) now gives the asserted probability estimate, since $\|f_l\Omega'\|^2$ is bounded below. The bounds are uniform over the finite ground mixtures. For the infinite-volume limit use weak convergence of the transfer spectral measures; continuous cutoffs supported in slightly enlarged tail intervals pass the estimates to the closed tails with the stated $\epsilon$, using the finite-box bounds with smaller $\epsilon$ first. Thus (47) concerns the original propagating square states on the full physical Hilbert space.
