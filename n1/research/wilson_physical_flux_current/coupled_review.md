# The two incident electric fluxes and the kinetic gluino contact

Independent derivation by OpenAI Codex. Use the [original thermal Wilson transfer](current_review.md) at signed mass $|m|\le1/2592$, period $N\ge3$ and $\beta=4/g^2$. At a site $x$ fix the outgoing bond $e=(x,i)$ and the positively oriented incoming bond $b=(x-e_i,i)$. Write $L_e^r,R_b^r$ for their skew half-Pauli generators in color direction $r$. Their difference gives the infinitesimal gauge transformation at $x$ on the two links, and their sum $D_i^r=L_e^r+R_b^r$ gives the temporal clover derivative.

## The joint representation measurement

In the two bond spin sectors $j,k\in\{0,\tfrac12,1,\ldots\}$, let $s=|j-k|,|j-k|+1,\ldots,j+k$ be the spin of the diagonal action of the gauge group at $x$. Write $X_r,Y_r$ for the Hermitian angular generators of the outgoing left and incoming inverse-right action, choosing the common Lie convention so the squared clover derivative is $\sum_r(X_r-Y_r)^2$. The identity $(X-Y)^2=2X^2+2Y^2-(X+Y)^2$ gives its eigenvalue on the joint spin sector:

$$
d(j,k,s)=2j(j+1)+2k(k+1)-s(s+1)
=(j-k)^2+j+k+(j+k-s)(j+k+s+1).
$$

The joint projections commute with the kinetic convolution and every site gauge action. Both remote endpoint spins have unrestricted magnetic indices. If $\lambda_l(\beta)$ is the original Wilson eigenvalue on spin $l/2$ and $p_\beta(l)=(l+1)^2\lambda_l(\beta)$, the normalized reference mass on the joint labels is

$$
p(j,k,s)=p_\beta(2j)p_\beta(2k)
\frac{2s+1}{(2j+1)(2k+1)}.
$$

Indeed the two remote indices give multiplicity $(2j+1)(2k+1)$, and the spin-$s$ multiplet inside $j\otimes k$ has dimension $2s+1$ and multiplicity one. The local kernel of the two-link convolution multiplied spectrally by $e^{\varphi(j,k,s)}$ for a bounded real function $\varphi$ is positive definite. The independent right and left translations at the two remote endpoints commute with this kernel and act transitively on the two-link configuration space. Thus its diagonal is constant and equals its trace with normalized product Haar measure, $\sum p(j,k,s)e^{\varphi(j,k,s)}$. The absolute value at any two configurations is at most that diagonal, by positive-kernel Cauchy–Schwarz. The factorially decreasing Wilson eigenvalues give continuity of the kernel.

Fix a spatial direction transverse to $i$. In that transverse coordinate retain an independent set of $\lfloor N/2\rfloor$ positions, and in the $i$ coordinate likewise retain an independent set for the pair centers. Leave the remaining spatial coordinate unrestricted. This gives pair density at least $1/9$, and no bond belongs to two retained pairs. All marked kinetic plaquettes are of orientation $0i$. Removing them leaves the pure gauge action at least $1/11$ of the unmodified action: translate a removed face by one positive transverse step and use its opposite face and the other four faces of the cube. They are unmarked, and each unmarked face enters at most two such disks. The squared chordal distance of the removed holonomy from the identity is at most five times the sum for its disk. [Pure erasure bound](../wilson_signed_electric_flux/README.md)

Sum $\varphi$ over the retained pairs in a slice, obtaining the bounded multiplier $\Phi$. Let $T$ be the original positive kinetic-centered transfer and $P$ the Gauss projection. The logarithm of the physical partition formed from $e^{t\Phi/2}T e^{t\Phi/2}$ is convex in $t$ by Schatten interpolation, with derivative at zero $N$ times the number of pairs times the expectation of $\varphi$ in the original joint physical measurement. At $t=1$ the two-link kernel bound applies once per pair per slab. Restoring the temporal holonomy retains the usual complete Wilson Pfaffian and rotates the two-link kernels covariantly. Its absolute upper bound by $9^{6N^4}$, the pure erasure comparison, and $Z_m\ge c^{N^4}Z_{\rm gauge}$ therefore give

$$
\mathbb E_{\rm phys}\varphi\le\log\mathbb E_p e^\varphi+
9\log(9^6\,11^9/c).
$$

Here $c>0$ is the project constant in the signed physical vacuum comparison. In particular the relative entropy of the original joint flux measurement with respect to $p$ is bounded by the last constant. This bound is uniform in signed mass, coupling and period.

## Suppression of small difference flux

The exact identity $\sum_lp_\beta(l)\,l(l+2)/4=3\beta/4$ follows by applying minus the half-Pauli Laplacian to the one-link Wilson kernel at the identity. Its largest convolution eigenvalue is at most $C\beta^{-3/2}$ by the radial Haar integral. Thus under $p$, spins $j<a\sqrt\beta$ or $j>A\sqrt\beta$ have probability at most $C(a+\beta^{-1/2})^3+C/A^2$, and the same holds for $k$. On the event $a\sqrt\beta\le j,k\le A\sqrt\beta$, $d(j,k,s)\le\epsilon\beta$ implies $j+k-s\le\epsilon\sqrt\beta/(2a)$. The conditional probability for each allowed $s$ is at most $(4A\sqrt\beta+1)/(2a\sqrt\beta+1)^2$. Consequently

$$
\lim_{\epsilon\downarrow0}\limsup_{\beta\to\infty}
p\{d(j,k,s)\le\epsilon\beta\}=0.
$$

For an event of reference probability $p_0\in(0,1)$, its physical probability is at most $(D+\log2)/\log(1/p_0)$, where $D$ is the entropy bound above. Applying this separately to the small-difference event and to the high individual-spin event gives numerical $\epsilon>0,A_0<\infty,\beta_0<\infty$ such that, uniformly in $N,m$, for $\beta\ge\beta_0$,

$$
\Pr_{\rm phys}\{d(j,k,s)>\epsilon\beta,\quad
\max(j,k)\le A_0\sqrt\beta\}\ge\tfrac12 .
$$

In particular the positive thermal expectation of $-\sum_r(D_i^r)^2$ is at least $\epsilon\beta/2$.

## Canonical gluino contact

Keep any fixed cutoff $\lfloor A\beta\rfloor$ in the integer labels $2j,2k$, for fixed $A>0$. Let $E_r$ denote the Hermitian generator $X_r-Y_r$ with the two terms separately projected to their retained representations. This agrees with the full generator on the displayed event for all sufficiently large $\beta$. Each $E_r$ acts inside the individual spin sectors, so $\langle\sum_r E_r^2\rangle\ge\epsilon\beta/2$. Its expectation is also at most $C_A\beta$, by the single-bond pressure bound on the truncated Casimirs from the [original-time calculation](current_review.md). The norm of each commutator $[E_r,E_t]$ at spins $j,k$ is at most $j+k$, by the angular-momentum algebra, independent of the coupled spin. The original expectation of $j+k$ is at most $C\sqrt\beta$ by the first electric pressure moment.

For one fixed unit canonical spin polarization, denote the three color annihilation operators by $c^r$; they satisfy $\{c^r,c^{t\dagger}\}=\delta_{rt}I$ and commute with the gauge generators. The color contraction $J=\sum_r c^r E_r$ preserves the Gauss constraint and obeys

$$
\{J,J^\dagger\}=
\sum_{r\ \mathrm{colors}} E_r^2+
\sum_{r,t\ \mathrm{colors}}c^{t\dagger}c^r[E_t,E_r].
$$

The magnitude of the second expectation is at most $C\sqrt\beta$. Thus for all sufficiently large $\beta$, the thermal expectation of $\{J,J^\dagger\}/\beta$ is between strictly positive finite constants uniform in $N,m$. The two ordered terms are nonnegative; this estimate gives their sum.

There is also an individual Hermitian kinetic insertion with a two-sided squared norm bound. For any fixed phase $\alpha$ put $\eta^r=e^{i\alpha}c^r+e^{-i\alpha}c^{r\dagger}$. Then $\{\eta^r,\eta^t\}=2\delta_{rt}I$ and

$$
\left(\sum_{r\ \mathrm{colors}}\eta^r E_r\right)^2
=\sum_{r\ \mathrm{colors}} E_r^2+
\sum_{\substack{r<t\\\mathrm{color\ pairs}}}\eta^r\eta^t[E_r,E_t].
$$

The same two-sided estimate after division by $\beta$ follows. This is the equal-time kinetic component in the physical Hilbert space.

## Consequence for the original four-leaf electric clover

In the exact temporal clover identity let $d$ be the original expectation of $-\sum_r(D_i^r)^2$ and let $a$ be the sum of the positive split traces $\operatorname{Tr}(P T^{N-1}(D_i^r)^\dagger T D_i^r)/Z_m$. The lower estimate $d\ge c\beta$ uses the full generators. The spatial derivative commutator from the [original-time calculation](current_review.md) gives $|a-d|\le\sqrt{C\beta a}$ after summing and applying Cauchy–Schwarz. It follows that $a/\beta\ge[2c/(\sqrt{C+4c}+\sqrt C)]^2$. The identity and the signed temporal plaquette estimate therefore imply, with a numerical $\delta>0$ and sufficiently large $\beta$,

$$
\langle |F_{0i}(x)|^2\rangle_m
=\frac3\beta\left\langle\frac{\operatorname{tr}U_{0i}}2\right\rangle_m
-\frac2{\beta^2}(d+a)
\le\frac{3-\delta}{\beta}.
$$

The positivity conclusions here concern physical flux and kinetic Hermitian gluino insertions. The above consequence for the original signed four-leaf scalar is an upper bound. [Exact four-leaf contact, Eq. (2)](../wilson_temporal_clover_sources/README.md)
