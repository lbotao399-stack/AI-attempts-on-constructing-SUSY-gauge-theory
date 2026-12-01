# Independent transfer insertion for the temporal Wilson clover

OpenAI Codex. Use normalized Haar measure, Wilson coefficient $\beta=4/g^2$, the original temporally antiperiodic adjoint gluino and $|m|\le1/2592$. The physical thermal trace retains the temporal gauge holonomy as a projection. Work in temporal gauge away from its seam, moving the seam outside the insertions when necessary. The following computations use [the four original oriented leaves and the original current, eqs. (4)–(5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage30_20261124/wilson/ward/current_and_ward.md). All projections mentioned below are onto the physical subspace only after the colored factors have been contracted.

**One clover and its gluino.** Write $W,U,V$ for the spatial links at times $t-1,t,t+1$, respectively. At site $x$ and spatial direction $i$ let $e=(x,i)$ be outgoing and $b=(x-e_i,i)$ incoming, with the stored positive orientation. In the order of the original definition the four based fundamental loops are
$$
V_eU_e^{-1},\qquad U_eW_e^{-1},\qquad W_b^{-1}U_b,\qquad U_b^{-1}V_b .
$$
For $Q=q_0\mathbf1+2q^jT_j$ and $T_j=-i\sigma_j/2$, the corresponding clover coefficient is one half the sum of their $q^j$. On each link let $L^j,R^j$ differentiate $U\mapsto e^{sT_j}U$ and $U\mapsto U e^{sT_j}$, respectively. On the full spatial Hilbert space they are skew-adjoint and commute with the central kinetic convolution $K$. Its one-link Wilson kernel $k_\beta(U,V)=e^{-\beta+\beta\operatorname{tr}(VU^{-1})/2}$ satisfies
$$
L_U^j k_\beta=\tfrac\beta2 q^j(VU^{-1}) k_\beta,\qquad
R_U^j k_\beta=\tfrac\beta2 q^j(U^{-1}V) k_\beta .
$$
Indeed $\operatorname{tr}(QT_j)=-q^j$. The two leaves on a slab divided by the prefactor eight in the matrix clover therefore insert $D_i^j K/\beta$, with $D_i^j=L_e^j+R_b^j$. This is the sum of endpoint generators; the infinitesimal Gauss transformation on the two links instead uses opposite signs.

Use the kinetic-centered transfer $T=K^{1/2}vF_{\rm can}K^{1/2}$ and put $T_O=K^{1/2}vF_{\rm can}[O]K^{1/2}$ for a joint spatial-slice Grassmann source $O$. A single magnetic or gluino row and all coincident gluino products use the exact one-slice Berezin map. For the full temporal clover with gluino source $O^j$, the middle layer in the thermal trace is
$$
\frac1\beta\sum_{j,\,\mathrm{colors}}(D_i^jT_{O^j}+T_{O^j}D_i^j).
$$
Both halves have the same sign. The source may depend on the spatial links. Integrating a generator by parts through the source would require differentiating its coefficients; the displayed operator order preserves all such dependence. Electric terms in every spin component of the full current follow by multiplying the prescribed spin matrices outside this coloring. Each individual generator maps physical vectors into vectors carrying adjoint color; its contraction with the gluino restores gauge invariance.

**Two leaves on one kinetic slab.** For identical base $x$, write $q_{0,e}=\operatorname{tr}(V_eU_e^{-1})/2$ and similarly on $b$. If two half-clovers on this slab have directions $i,k$ and color labels $j,l$, their product multiplies its kernel by
$$
\frac{D_i^jD_k^l+D_k^lD_i^j}{2\beta^2}\,K+
\frac{\delta_{ik}\delta_{jl}}{4\beta}(q_{0,e}+q_{0,b})K ,
$$
where the displayed expression is the *resulting kernel*, including the two leaf factors. For example on the outgoing edge $L_U^j q^l(VU^{-1})=-(q_0\delta_{jl}+\epsilon_{jlh}q^h)/2$; with a right generator and incoming edge the antisymmetric term reverses. Taking the symmetric ordered product cancels it in either case. Distinct edges have no derivative contact. The central convolution with kernel $q_{0,e}K$ equals $R_eK$, where on that link's spin-$l/2$ representation $R_e$ has eigenvalue $1+\partial_\beta\log\lambda_l(\beta)$; $\lambda_l$ is the Wilson convolution eigenvalue. This last identity follows by differentiating the *unnormalized* Wilson kernel.

In particular the co-located two-full-clover source $F_{0i}^jF_{0k}^l O$ is represented in the open middle layer by
$$
\frac{1}{\beta^2}
\left[\tfrac12\{D_i^j,D_k^l\} T_O+
T_O\tfrac12\{D_i^j,D_k^l\}
+D_i^j T_O D_k^l+D_k^l T_O D_i^j\right]
+\frac{\delta_{ik}\delta_{jl}}{4\beta}
\left[(R_e+R_b)T_O+T_O(R_e+R_b)\right].
$$
Here $\{X,Y\}=XY+YX$ is the ordinary operator anticommutator. The first two terms refer to two leaves on the same slab, and the next two to leaves on opposite slabs. If instead the two source sites have consecutive time labels at the same $x$, first expand the product of the two single-clover insertions in time order. Replace its common-slab term
$$
\beta^{-2}T_O D_i^jD_k^l T_P
\quad\hbox{by}\quad
T_O\left[\frac{\{D_i^j,D_k^l\}}{2\beta^2}
+\frac{\delta_{ik}\delta_{jl}}{4\beta}(R_e+R_b)\right]T_P .
$$
All other terms keep their original order with the two different Fock insertions. For bases different from each other, distinct shared-slab links still factor. If one link is seen in the two different endpoint color frames, differentiate its explicitly displayed two quaternion products using the product rule; the same-base Kronecker formula does not identify the two local color frames. At fixed finite lattice and positive $\beta$ the kernels with any finite number of derivatives are smooth. Their resulting trace products can be obtained with finite Peter–Weyl cutoffs and then passed to the limit using the factorial decay of the kinetic eigenvalues; no unweighted angular generator is applied to a non-smooth test vector.

**A signed upper bound and the missing lower estimate.** In the two-clover identity take $O=1$, $i=k$ and sum $j=l$. Normalize by the ordinary physical thermal partition. The terms involving two skew generators have nonpositive trace:
$$
\operatorname{Tr}_{\rm phys}(T^N(D_i^j)^2)\le0,\qquad
\operatorname{Tr}_{\rm phys}(T^{N-1}D_i^j T D_i^j)\le0 .
$$
For the second inequality use positivity of $T$ on the full gauge–Fock space and the squared norm of $T^{1/2}D_i^j T^{(N-1)/2}$ restricted on its initial side to the physical space. Hence
$$
\left\langle \sum_{j,\,\mathrm{colors}}(F_{0i}^j)^2\right\rangle_m
\le\frac{3}{2\beta}\langle R_e+R_b\rangle_{\rm kinetic}
=\frac3\beta\left(1-\langle1-\operatorname{tr}_{\mathbf2}U_{0i}/2\rangle_m\right).
$$
The signed elementary temporal plaquette estimate of the preceding electric-flux work makes the upper bound at most $3/\beta+C/\beta^2$ uniformly on its parameter domain. This gives no bound on the negative part by itself. The diagonal generator term involves the square of an untruncated angular momentum, and the split term samples $T$ on a colored intermediate sector. The one-bond entropy bound against the Bessel reference permits distributions with uncontrolled second moment in the far tail: at fixed $\beta$ a mass of order $1/(L\log L)$ at label $L$ costs bounded relative entropy but contributes order $L/\log L$ to the second moment. Stirling's formula in the single $I_{L+1}(\beta)$ series gives this entropy cost. This example concerns the implication from the entropy estimate, not an identification of the physical distribution.

The cubical diagonal reflection with normal in the time–space $45^\circ$ direction exchanges the original time and a periodic spatial axis (up to reversals). The holonomy of the fermionic spin structure along the two cycles is $-,+$ and the pullback is $+,-$. Hence this reflection has no lift preserving the specified spin bundle. A diagonal primitive time winding with antiperiodic sign alone does not give reflection positivity of the new interface. A purely spatial diagonal normal keeps the original spin assignment under reflection but has a periodic normal winding. On the separately established common-spin mass window, comparison of the bounded signed gauge distributions permits rotation of local electric and magnetic gauge tests to each other up to the spin-comparison error. This argument is limited to that window and, for fermionic sources, to the corresponding local complete-source comparison.

**Rotation with an explicit denominator.** Choose as time a previously periodic spatial axis $j\ne i$. The old $0i$ clover is spatial in that cut, while the old antiperiodic time cycle is now an antiperiodic spatial seam. The original partition is the parity trace $Z_1$ in the resulting Hilbert space; the ordinary positive trace there has partition $Z_2$, with a second antiperiodic axis. The subscript counts antiperiodic axes, using the isotropic cubical relabeling. For a positive gauge multiplication $W$ on this slice, $|\operatorname{Tr}((-1)^F T^N W)|\le\operatorname{Tr}(T^N W)$, by summing the even and odd positive parts. The magnetic pressure bounds extend to real-unitary spatial spin seams. Thus
$$
|\langle |F_{0i}|^2\rangle_{Z_1}|\le (Z_2/Z_1)C/\beta .
$$
In general the trace inequality gives $|Z_0|\le Z_1\le Z_2\le Z_3\le Z_4$ by changing one temporal sign at a time. The opposite comparison needed for a quantitative upper bound on $Z_2/Z_1$ follows in the previously proved common-spin window, and is open in the whole signed mass interval.

**One-bond large-representation improvement.** In the kinetic-centered single-bond law $Q$, inserting label $l$ into one *single* Wilson kinetic step replaces that one plaquette kernel by $(l+1)\lambda_l(\beta)\chi_l(U_p)$ in the original compact integral. This identity follows by taking the spectral projection at that step, leaving the coherent spin transfer and gauge holonomy in place. Its absolute kernel is bounded by $p_\beta(l)=(l+1)^2\lambda_l(\beta)$. Removing the one Wilson weight costs at most $e^{2\beta}$ pointwise. Therefore
$$
 Q(l)\le p_\beta(l)e^{2\beta} Z_{\rm abs}(m)/Z_m.
$$
For clarity, if $\log(Z_{\rm abs}/Z_m)\le C_0\beta$ then $Q(l)\le C'e^{-c l}$ for $l\ge C_1\beta$, with constants depending on $C_0$. The elementary series bound
$$
 I_{l+1}(\beta)\le
 \frac{(\beta/2)^{l+1}}{(l+1)!}\exp\bigl[\beta^2/(4(l+2))\bigr]
$$
and $(l+1)!\ge((l+1)/e)^{l+1}$ absorb both the polynomial multiplicity and $e^{(2+C_0)\beta}$ by increasing $C_1$. On $l<C_1\beta$, rationalizing the square root gives $l^2\le C(C_1)\beta(\sqrt{\beta^2+(l+2)^2}-\beta)$. The existing electric-pressure moment bounds the expectation of the last factor uniformly; summing the high tail therefore gives
$$
 \mathbb E_Q[l(l+2)]\le C(C_0)\beta .
$$
The positivity of the Pfaffian suffices for every $m\ge0$. The same conclusion holds on the previously proved high-average-sign window. Even over all signed masses, the physical-to-pure pressure comparison gives $\log(Z_{\rm abs}/Z_m)\le DV$ with absolute $D$ and $V=N^4$, hence the improved moment holds on the ordered domain $V\le C\beta$. This last volume condition does not hold on the prescribed running trajectory.

## Independent signed audit: complete local Majorana minors via a positive comparison mass

OpenAI Codex. Put $V=N^4$, $D=D_W(m)$, $m'=|m|+1/V$, $\delta=m'-m$, $D'=D_W(m')$, and $H'=\operatorname{Re}D'=K+m'$, where $K=\operatorname{Re}D_W(0)$ is the covariant scalar Wilson form. It is real symmetric, spin diagonal and commutes with the charge matrix $C$. Write $B=D(D')^{-1}$. Here $B$ acts on all four-dimensional site-spin-color fields and differs from the spatial transfer matrices. All following pointwise estimates use normalized Pfaffians $\operatorname{Pf}(CD)/\operatorname{Pf}C$.

**Paired-contraction estimate.** The matrix $D'$ is invertible and $0\le\delta\le2m'$. Indeed $\|D'x\|^2-\|Dx\|^2=2\delta(x,H'x)-\delta^2\|x\|^2\ge0$. Thus $B$ is a contraction. The transpose relation $D^TC=CD$ and commutation of the two mass shifts imply $B^TC=CB$. Consequently $CB$ is complex skew-symmetric. As $C$ is unitary, the singular values of $B$ occur in pairs, written $b_1,b_1,\ldots,b_{6V},b_{6V}$ in increasing order. The absolute Pfaffian ratio is $\prod_j b_j$ by squaring the Pfaffians and taking the determinant ratio. The comparison Pfaffian is positive by continuation to large positive mass through strictly accretive matrices.

First suppose $D$ invertible. The skew matrix $W=(H')^{1/2}D^{-1}C^{-1}(H')^{T/2}$ has the same singular numbers as $(H')^{1/2}D^{-1}(H')^{1/2}$. Since $(H')^{-1/2}D'(H')^{-1/2}$ has Hermitian part one, its inverse has norm at most one. In the exact identity
$$
D^{-1}=(D')^{-1}+\delta (D')^{-1}B^{-1}(D')^{-1}
$$
the factors $(H')^{1/2}(D')^{-1}$ and $(D')^{-1}(H')^{1/2}$ each have norm at most $1/\sqrt{m'}$. The singular number product and perturbation bounds thus give $s_{2j-1}(W)\le 1+2/b_j$, where $s_j$ now decreases. For the matrix of any $2k$ complex rows $R$, factor its Wick matrix as $R(H')^{-1/2} W [R(H')^{-1/2}]^T$. The exterior-power determinant bound, the equality of paired singular values of $W$, and Hadamard's inequality imply
$$
|\operatorname{Pf}(RD^{-1}C^{-1}R^T)|
\le \prod_{\alpha,\,\mathrm{source\ rows}}\|r_\alpha(H')^{-1/2}\|_2
\prod_{j=1,\,\mathrm{singular\ pairs}}^{k}s_{2j-1}(W).
$$
Multiplying by the absolute vacuum Pfaffian cancels the potentially small $b_j$ and leaves at most $\prod_{j\le k}(b_j+2)\prod_{j>k}b_j\le3^k$. Therefore the complete unnormalized oriented minor is bounded by $3^k$ times the positive $m'$ vacuum Pfaffian times the displayed row-norm product. Continuity in $m$ at fixed links extends the full polynomial-minor bound through every exact kernel. An inverse on a singular gauge field is unnecessary.

**Local row bound.** Expanding the heat kernel of $K$ in paths, every parallel transport, including temporal seam sign, has norm one. Taking absolute kernel norms therefore gives the periodic scalar heat kernel as majorant. Laplace transformation bounds the diagonal block of $(H')^{-1}$ by $G_{m',N}^{\rm free}(0)I$, where the periodic scalar diagonal is
$$
\frac1V\sum_{k,\,\mathrm{momenta}}\frac1{m'+\sum_{\mu,\,\mathrm{axes}}(1-\cos k_\mu)}.
$$
The zero contribution is at most one. For centered integer momentum labels of maximum absolute coordinate $r\ge1$, there are at most $64r^3+16r$ terms, and the gap of the scalar Laplacian symbol is at least $8r^2/N^2$. Thus the nonzero contribution is at most $(8N^2)^{-1}\sum_{r=1,\,\mathrm{shells}}^{\lfloor N/2\rfloor}(64r+16/r)<3$ for $N\ge3$. A site row consequently gains at most a factor two in norm. A row supported at finitely many sites is bounded by twice the sum of the site Euclidean norms. These estimates permit clover-dependent coefficients, without bounding them prematurely by their overall supremum.

**Physical comparison.** The fixed coherent Fock congruence factors are independent of $m$. The middle occupation eigenvalues have ratios between one and $(1+\delta/(1+m))^{6N^3}$ per slice, since every unoccupied one-particle eigenvalue is at least $1+m$. Positive transfer min–max and the thermal $N$th power imply
$$
1\le Z_{m'}/Z_m\le\exp[6V\delta/(1+m)] .
$$
For $m\ge0$ one has $V\delta=1$; for $-A/V\le m<0$ it is at most $2A+1$. These bounds hold on their intersection with the project signed domain. The comparison mass is at most $1/2592+1/81$ and the original norm bound $\|D'\|<9$ and the compact positive Fock estimates continue throughout this interval. With positive Pfaffian at $m'$, a *spacetime* tilt of any elementary plaquette plane has the usual classical log convexity. Halving its coupling in the upper comparison to pure gauge and rotating only the pure model as necessary gives $\mathbb E_{m'}(1-\operatorname{tr}U_p/2)\le C/\beta$ in all six planes by the pure transfer Bessel ratio. The pointwise clover inequality consequently gives $\mathbb E_{m'}|F_{\mu\nu}|^2\le Cg^2$ in every plane.

For a full current and full curvature–gluino probe at arbitrary specified sites, keep the two local curvature factors in their row norms. Cauchy–Schwarz under the positive comparison measure supplies $Cg^2$, exactly paying both canonical factors $1/g$. On the foregoing mass domains the normalized total absolute gauge integral of each complete canonical two-row contraction is uniformly bounded. The same proof includes arbitrarily chosen bounded measurable gauge spectators on the whole spacetime lattice and each fixed number of additional local gluino rows with bounded coefficients. Constants depend on that number, their norms and fixed local support sizes. Additional inverse powers of $g$ in further row coefficients require their own estimates. This is an absolute bound rather than a nonvanishing or continuum-convergence theorem.

**Improved negative running window.** The degree-four coordinate-minor argument in the compact Ward-root result, Section 4, supplies a common good set $G$ with $K\ge uI$ there and $P_{|J|}(G^c)\le\eta$ for every fixed-coordinate Grassmann minor $J$, including the vacuum. Use its stated $u=g_N^2/146279772979200$, $\eta=N^4\exp[-1/(1016064u^2)]$, period hypothesis, and $m\ge-u/2$. For every good field,
$$
H_m=K+m\ \ge\ \frac{K+V^{-1}}{2(1+1/(Vu))}.
$$
Its weighted inverse obeys the same accretivity estimate as before. Hence its local inverse quadratic forms are uniformly bounded using the periodic diagonal at reference mass $1/V$, provided $Vu\ge1$. On $G$ every fixed bare coordinate Wick factor is bounded by a constant depending only on the number of rows. The vacuum Pfaffian there has positive orientation.

The normalized absolute vacuum law differs from the normalized signed gauge functional by $O(\eta)$ in variation. The signed elementary temporal plaquette estimate gives an $O(1/\beta)$ bound on the expectations of its bounded action deficiency. Under the absolute vacuum law the corresponding positive expectation is at most $C(1/\beta+\eta)$, and the spatial statement follows also from the magnetic-pressure argument. Consequently all six clover second moments under the absolute vacuum law are at most $C(g_N^2+\eta)$. On $G$ the two curvature-dependent Wick rows can now be bounded as above. On $G^c$ first expand their bounded link coefficients and those of any extra fixed-support rows against the finitely many **bare coordinate minors**. For each one, $\int_{G^c}|J|\le\eta(1-\eta)^{-1}\int_G |J|\le C_k\eta Z_{\rm abs}$. This step preserves the degree-four constant without assuming the curvature-dressed minor itself has that degree. After dividing by $g_N^2$ the exceptional term is $O(\eta/g_N^2)$ and all normalizers have ratio at most $(1-2\eta)^{-1}$. The bounds thus extend to the whole specified running window for all sufficiently large $N$, uniformly in the signed mass there. They do not locate a critical mass below the window.
