# Wilson–Majorana Pfaffian, complete local sources and thermal reflection

Independent proof check, using the Wilson-window [proof at 7a44ebc](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7a44ebc9390f7c99a4be9e8adf090a20d219eef2/n1/research/wilson_bare_coupling_window/README.md) and the [physical transfer theorem, (19)–(23)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md).

## Vacuum law

Use the thermal lattice of side $N$, even for the link-reflection result below. Gauge links are periodic, adjoint Majorana spinors antiperiodic in time and periodic in space. Let $d$ bound the single-link polynomial degree of the vacuum Pfaffian and of every complete source under consideration. In the notation of the Wilson-window proof take $u=c_d K_0/\log N$, $g_N^2=K_0/\log N$, $K_0>0$, $|m|\le u/2$, and $R=\lceil u^{-1/2}\rceil$. Work throughout at sufficiently large $N$ so $|m|\le1/2592$, $g_N\le1$ and $2R+2<N$.

Let $G$ require in *each* translated box of $2R$ sites per side that its canonical $2^4$-vertex tiling have fewer than $R^4/1016064$ microboxes of least internal free-boundary covariant energy $\le14u$. Sections 3–4 of the cited proof imply, for every such nonzero complete polynomial $J$,

$$
\Pr_{|J|}(G^c)\le\epsilon=N^4 e^{-u^{-2}},\qquad
G\subset\{\operatorname{Re}D_W(0)>u I\}.
$$

Here the probability has density proportional to $|J|e^{-S_W/g_N^2}$ relative to product link Haar probability. Thus on $G$ the least singular value of $D_W(m)$ exceeds $u/2$. The canonically oriented real Pfaffian is positive there by continuity along the mass path to arbitrarily large positive mass, since the real part remains positive throughout. Its ratio to $\operatorname{Pf}C$ has the positive large-mass orientation. With $H=\gamma_5D_W(m)$, each Wilson hopping summand is a forward unitary on one spin projector and a backward unitary on its orthogonal complement. Hence $\|H\|\le |4+m|+4<9=M$. On $G$, set $Q=I-H^2/M^2$, $q=u^2/(4M^2)$, and $L=\lceil(\log N)^4\rceil$. Then $0\le Q\le(1-q)I$. From $|\operatorname{Pf}(CD_W)/\operatorname{Pf}C|^4=\det H^2$, the polynomial logarithm exceeds the vacuum logarithm by

$$
0\le \left[3N^4\log M^2-\frac14\sum_{\substack{1\le j\le L\\\mathrm{logarithm\ series}}}\frac{\operatorname{Tr}Q^j}{j}\right]-\frac14\operatorname{Tr}\log H^2
\le E=\frac{3N^4 e^{-q(L+1)}}{(L+1)q}.
$$

The trace has $12N^4$ rows. Multiply the exponential of the bracket by the Wilson weight and $\mathbf1_G$, then normalize to give a probability $\widetilde\nu$. The hard indicator factors over all translated boxes. Each diagonal trace is a sum of closed paths using at most $2j$ links. The interaction diameter in graph distance is at most $\max\{2L,4(2R-1),4\}$. At fixed physical circumference this diameter in physical units tends to zero. All local box spectra are seam independent because the seam restricts to a sign coboundary on the box. When $2L<N$ no closed traced path winds, so changing the spin boundary condition leaves the *truncated vacuum weight* invariant. Reflections and permutations of the axes permute its trace terms by the Wilson spin lift and the induced action on links. Orientation reversal may change the sign of $H$ under the spin lift, which cancels in $H^2$. The complete thermal determinant before truncation retains its prescribed spin structure.

Let $p$ be the vacuum absolute probability of $G^c$, $t=Z_m/Z_{\rm abs}$ the signed-to-absolute normalization ratio, and $s$ the signed $G^c$ mass normalized by $Z_{\rm abs}$. Then $|s|\le p\le\epsilon$, $t=1-p+s\ge1-2\epsilon$. On $G$, the normalized signed law $\nu$ equals $(1-p)/t$ times the absolute law conditioned on $G$. Their difference has total variation at most $(|s|+p)/t$. The polynomial replacement tilts the latter probability by a factor between $1$ and $e^E$ before normalization, giving

$$
\sup_{\|f\|_\infty\le1}|\nu(f)-\widetilde\nu(f)|\le \frac{2\epsilon}{1-2\epsilon}+e^E-1.
$$

Every term on the right tends to zero faster than $N^{-P}$ for each fixed $P>0$, since $qL\ge c(\log N)^2$ and $u^{-2}=(\log N)^2/(c_d K_0)^2$ with constants independent of $N$.

## Complete source insertions

For $2r$ original ordered rows let $J$ be their full Pfaffian minor with fixed Wick sign. On $G$ the Wick polynomial is $J/J_{\rm vac}$, with ordered Majorana covariance $H^{-1}\gamma_5 C^{-1}$. Let $P_L(H)=HM^{-2}\sum_{\substack{0\le j<L\\\mathrm{geometric\ series}}}Q^j$. Multiplication by $H$ gives $I-Q^L$. Hence

$$
\|H^{-1}-P_L(H)\|\le (2/u)e^{-qL},\qquad \|P_L(H)\|\le2/u\quad\text{on }G.
$$

The second inequality follows eigenvalue by eigenvalue from $0\le Q^L\le I$ and commutation. The source kernel $P_L(H)\gamma_5 C^{-1}$ has range $2L-1$. Its skewness follows from $(CD_W)^T=-CD_W$, $\gamma_5^T=C\gamma_5 C^{-1}$: the matrix $C\gamma_5$ is skew, $H^T=(C\gamma_5)H(C\gamma_5)^{-1}$, and $\gamma_5 C^{-1}=(C\gamma_5)^{-1}$. Thus the polynomial covariance gives a well-defined ordered Wick polynomial, including coincident contacts.

On $G$, both covariances bound the absolute Wick polynomial by $B_N=(2r-1)!!(2/u)^r$ times the product of the supremum Euclidean norms of the rows. Telescoping each pairing bounds its Wick replacement error by $rB_N e^{-qL}$. The complete-minor biased estimate controls singular configurations independently of this replacement. In fact for $A_J=\int|J|e^{-S_W/g_N^2}dU$,

$$
(1-\epsilon) A_J\le B_N Z_{\rm abs},\qquad
\frac{1}{Z_m}\int_{G^c}|J|e^{-S_W/g_N^2}dU
\le \frac{\epsilon B_N}{(1-\epsilon)(1-2\epsilon)}.
$$

The signed good-part normalization costs at most $B_N\epsilon/(1-2\epsilon)$, the polynomial tilt at most $B_N(e^E-1)$. Fixed-degree source families with cutoff-polynomially bounded row norms therefore inherit faster-than-every-power accuracy, also with any bounded gauge spectator by its supremum norm. Complete linear combinations follow by the triangle inequality on their fixed number of terms. Physically local rows yield shrinking support after polynomial replacement. A complete source is evaluated on the reflected *product* before Wick contraction, allowing contractions between the halves.

## Link reflection for bounded gauge observables

This extension uses the explicit unprojected kernel in transfer identity (19). Put $N=2h\ge4$ and reflect $t\mapsto 2h-1-t$. Take any bounded measurable gauge-invariant function $F$ of links with both endpoints in the positive half $t=0,\ldots,h-1$. Under reflection reverse time and take the complex conjugate. Temporal gauge fixing leaves a single Haar holonomy at the crossing $2h-1\to0$. No crossing link occurs in either $F$ or its reflection. Their evaluations after gauge fixing use unit internal temporal links and spatial-link tuples in the respective halves. Denote the resulting positive-half function by $F(U_0,\ldots,U_{h-1})$. It is invariant under the common time-independent spatial gauge group. Here each $U_j$ is one whole spatial slice.

The full-space transfer kernel is $T(U,V)=M_g(U)K(U,V)M_g(V)$, Hermitian with $T(V,U)^\dagger=T(U,V)$; its integral operator is positive trace class. At fixed cutoff the spatial Haar space is compact and the Fock factor is finite dimensional, so this matrix-valued kernel is bounded. Define the half-slab integral kernel by

$$
B_F(U_0,U_{h-1})=\int F(U_0,\ldots,U_{h-1})\,
 T(U_0,U_1)\cdots T(U_{h-2},U_{h-1})\,dU_1\cdots dU_{h-2} .
$$

This kernel gives a bounded Hilbert–Schmidt operator at fixed cutoff. The joint invariance of $F$ and gauge covariance of $T$ imply that $B_F$ commutes with the residual gauge representation. Reflection of the half slab reverses all its kernels and conjugates $F$, producing $B_F^\dagger$. At each intermediate slice the adjacent $M_g$ factors multiply to the original spatial weight and Fock density $M_g(U)^2=v(U)F_\kappa(U)$; thus the explicit coherent trace formula still holds with the jointly measurable scalar $F$ inserted. Fubini is valid because there are finitely many compact slices and all factors are bounded. The unmarked transfer factor at each of the two cuts supplies $T$ and the single remaining holonomy averages to the orthogonal projector onto the physical subspace. Gauge invariance permits restriction of $B_F$ and $T$ to that subspace, where cyclicity gives

$$
\nu((\Theta F)F)=
\frac{\operatorname{Tr}_{\rm phys}(B_F^\dagger T B_F T)}{\operatorname{Tr}_{\rm phys}T^{2h}}
=\frac{\|T^{1/2}B_F T^{1/2}\|_{\rm HS,phys}^2}{\operatorname{Tr}_{\rm phys}T^{2h}}\ge0.
$$

Taking $F=1$ restores exactly $\operatorname{Tr}_{\rm phys}T^{2h}$ in the numerator. This argument uses the ordinary thermal trace, integrated holonomy and a link-reflection cut strictly outside both supports. It proves for the approximate gauge law

$$
\operatorname{Re}\widetilde\nu((\Theta F)F)\ge
-\left[\frac{2\epsilon}{1-2\epsilon}+e^E-1\right]\|F\|_\infty^2.
$$

The real part is superfluous when the law is exactly reflection invariant. Positivity follows along any sequence for which the reflected expectations converge with polynomially bounded test norms. The cited physical theorem separately supplies the positive-time continuous slice-coefficient fermionic source algebra with its precise involution. A claim for general fermionic time-link tags would require its own operator dictionary. The vanishing physical range and the conditional positivity statement give neither a critical trajectory nor continuum convergence, supersymmetry or a Haag–Kastler net.

## All sixteen spin structures and physical fermion parity

Choose independently in each coordinate direction a periodic or antiperiodic spin sign, denoting the resulting four signs by $\sigma$. Take $d$ to cover all sixteen vacuum Pfaffians. Each translated box in the definition of $G$ lifts to a box in $\mathbb Z^4$, and each flat spin sign restricts there to a site-sign coboundary. All local free-boundary spectra, including those of seam-crossing boxes, are therefore identical. The localization energy inequality uses the unitarity of each edge transport and applies to every spin structure. On this *same* $G$ all sixteen real parts obey $\operatorname{Re}D_{W,\sigma}(0)>uI$, and every Pfaffian has its positive large-mass orientation. Thermal positivity and $\Pr_{\rm abs}(G)\ge1-\epsilon>0$ imply that $G$ has positive product Haar measure. Each spin Pfaffian is positive there, so the sixteen absolute normalizers are strictly positive. The complete single-link polynomial inequality applies to each.

Write $A$ for the integral of the polynomial vacuum weight on $G$, before normalization and including $e^{-S_W/g_N^2}$. It is identical for every spin structure when $2L<N$ because all closed walks in its logarithm have zero winding. For a fixed spin structure let $Z_{\sigma,G}$ be the exact positive contribution from $G$. The logarithm remainder and the absolute minor estimate give

$$
e^{-E}A\le Z_{\sigma,G}\le A,\qquad
(1-\epsilon) Z_{\sigma,\mathrm{abs}}\le Z_{\sigma,G}\le Z_{\sigma,\mathrm{abs}},\qquad
(1-2\epsilon) Z_{\sigma,\mathrm{abs}}\le Z_\sigma\le Z_{\sigma,\mathrm{abs}}.
$$

Consequently $(1-2\epsilon)e^{-E}A\le Z_\sigma\le A/(1-\epsilon)$ simultaneously for all $\sigma$. This concerns canonical Berezin orientation, with $\operatorname{Pf}(CD_W)/\operatorname{Pf}C>0$ at positive mass. The same fixed ordering of the original Majorana coordinates can be used for all signs.

Fix the three spatial signs. The physical transfer construction still has real unitary spatial shifts and the same bound $B\ge(1-6\kappa)I$ for the one-slice operator in (1)–(3), where $\kappa=1/[2(m+4)]$. Write $\Pi=(-1)^{\mathsf F}$ for Fock fermion parity, positive on the empty state and negative on one-particle states. The slice Fock density (3) is even. The gauge group action is even. Thus the physical positive transfer $T$ commutes with $\Pi$. The coherent closure in (4)–(7),(21)–(23) uses an ordinary trace for antiperiodic time. Inserting $\Pi$ at the closure changes the sign of its odd coherent arguments and gives periodic time. There is no multiplicative spin-seam determinant: the same Berezin integral and basis order are used on every slice, and the only changed operation is insertion of $\Pi$ in the Fock trace. For one uncoupled coherent mode with slice matrix $\mathrm{diag}(b,2\kappa)$ both sides explicitly yield $b+2\kappa$ and $b-2\kappa$, respectively. The large-mass empty-state sign is positive. The hopping-to-canonical Jacobian $(2\kappa)^{6N^4}$ and any Wilson gauge normalization are common, so

$$
\frac{Z_{\mathrm{periodic\ time}}}{Z_{\mathrm{antiperiodic\ time}}}
=\frac{\operatorname{Tr}_{\rm phys}(\Pi T^N)}{\operatorname{Tr}_{\rm phys}T^N}.
$$

The source checks both boundary signs by full complementary Pfaffians in its exact one-, two- and three-slice tests. [Transfer proof and tests](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md) [Canonical Jacobian, eqs. (1)–(2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/423f209/n1/research/stage35_followup_20261124/sources/wilson_source_compatibility.md)

Write $T_+$ and $T_-$ for the restrictions to the even and odd physical subspaces and $p_\pm=\operatorname{Tr}T_\pm^N/\operatorname{Tr}_{\rm phys}T^N$. The previous two displays yield

$$
0\le p_-=\frac12\left(1-\frac{Z_{\mathrm{periodic\ time}}}{Z_{\mathrm{antiperiodic\ time}}}\right)
\le\frac{1-(1-2\epsilon)(1-\epsilon)e^{-E}}{2}\le\frac{3\epsilon+E}{2}.
$$

For a bounded odd operator $B$ on the physical Hilbert space, let $B_{-+}$ and $B_{+-}$ denote its two blocks between the parity subspaces, with incoming sector on the right. For an integer time separation $0<s<N$, put $\alpha=s/N$. Schatten Hölder with exponents $2/\alpha,\infty,2/(1-\alpha)$ gives

$$
\|T_-^{s/2}B_{-+}T_+^{(N-s)/2}\|_{\rm HS}^2
\le (\operatorname{Tr}T_-^N)^\alpha\|B\|^2(\operatorname{Tr}T_+^N)^{1-\alpha}.
$$

Adding the two squared norms and using cyclicity gives

$$
0\le\frac{\operatorname{Tr}_{\rm phys}(T^{N-s}B^\dagger T^s B)}{\operatorname{Tr}_{\rm phys}T^N}
\le \|B\|^2\left[p_-^\alpha p_+^{1-\alpha}+p_+^\alpha p_-^{1-\alpha}\right].
$$

For $s/N\in[\delta,1-\delta]$ with fixed $0<\delta\le1/2$, the last bound is at most $2\|B\|^2[(3\epsilon+E)/2]^\delta$ at sufficiently large $N$. It is smaller than every inverse power of $N$ for every cutoff-polynomially bounded family of such operators. This estimate holds on the displayed bare-mass window, for the ordinary normalized thermal state. It measures thermal odd-sector weight; exponentially growing operator norms, ground-state excitation energies, and a tuned supersymmetric continuum trajectory require additional input.
