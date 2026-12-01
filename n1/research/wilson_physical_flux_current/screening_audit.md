# Independent audit of the local electric-energy tail on the physical Wilson torus

OpenAI Codex. In the ordinary positive physical transfer of the signed-mass adjoint Wilson–Majorana theory, write $\beta=4/g^2\ge4$, $|m|\le1/2592$, and let $N\ge3$ be the common period. For one spatial gauge bond put $u_l=-\log(\lambda_l/\lambda_0)$, where $\lambda_l=2e^{-\beta}I_{l+1}(\beta)/\beta$ is its Wilson kinetic eigenvalue in spin $l/2$. Write $Q$ for the joint thermal probability of the commuting gauge-bond representation projections on one kinetic slice.

**Claim.** There are numerical $A,c,C>0$ independent of $N,\beta,m$ such that for any chosen bond $e$ and $h\ge A\beta$,

$$
Q\{u_{l_e}\ge h\}\le C e^{-c h},\qquad
\mathbb E_Q[l_e(l_e+2)]\le C\beta .
$$

## Bounds for a fixed box and a fixed inside assignment

The established Bessel ratio bounds give $c\,l\log(1+l/\beta)\le u_l\le C\,l\log(1+l/\beta)$ for $l\ge1$. Indeed the successive increments lie between $\operatorname{arsinh}((j+1/2)/\beta)$ and $\operatorname{arsinh}((j+1)/\beta)$ at $j=1,\dots,l$. Use the last half of the terms for the lower bound and the largest term for the upper. In particular for fixed $\delta>0$, $\sum_{l\ge0}e^{-\delta u_l}\le C_\delta(1+\sqrt\beta)$ by splitting at $l=\beta$. Also $\log(l+1)\le\delta u_l+C_\delta\beta$. For example the latter is immediate at $l\le B_\delta\beta$, while for larger $l$ the first lower bound wins. [Electric kinetic estimates](../wilson_signed_electric_flux/review.md)

Take a spatial box of even side $2r<N$, and let $I_r$ be all bonds with both endpoints in the box using its open cubical edges. A final box consists of every bond of the torus. In either case $|I_r|\le C r^3$, with $r$ the step number in the nested construction below. Write $E_r=\sum_{e\in I_r}u_{l_e}$ and $S_r$ for the sum restricted to bonds incident to a boundary vertex. In the full torus $S_r=0$. Fix all integer labels $\boldsymbol l$ on $I_r$. Their joint projection commutes with the Gauss action and with the kinetic convolution.

Remove every spatial plaquette touching a bond of $I_r$ and set to zero each spatial hopping on these bonds. The positive one-slice gauge–Fock multiplication changes by factors between $e^{-C\beta r^3}$ and $e^{C\beta r^3}$ in quadratic form order. Each removed spatial plaquette costs at most $2\beta$, and the finite-rank coherent relative derivative for a single hopping costs an absolute constant even when the other hopping strengths have already been reduced. The kinetic convolution is retained on every bond. Congruence and positive eigenvalue min–max therefore give these comparisons to the power $N$ for full or fixed-projection trace comparisons. The cost after the time root is $e^{C\beta r^3}$. [Single-bond detachment and projection comparison](tube_review.md)

After this detachment the transfer factors into the independent kinetic convolutions on $I_r$ and the complementary transfer. Decompose the complementary gauge–Fock space at the vertices of the box into tensor products of irreducibles of spins $q_v$ and their multiplicity spaces. Outside Gauss constraints are retained. The complementary positive transfer acts on the multiplicity spaces, by equivariance. Its trace weights for the $q_v$ are nonnegative. Upon imposing all remaining Gauss constraints, the factor at each vertex is

$$
m_v(\boldsymbol l,q)=
\dim\operatorname{Inv}\left(V_{q_v}\otimes
\bigotimes_{e\ni v,\ e\in I_r} V_{l_e/2}\right).
$$

Self-duality of $SU(2)$ spins accommodates incoming orientations. The product of these integer multiplicities multiplies the complementary trace weight and the power $N$ of the internal kinetic product. At an interior vertex the complement carries only the two triplets of site fermionic modes, of maximum spin two: $\bigwedge^\bullet(V_1\oplus V_1)=8V_0\oplus12V_1\oplus4V_2$. At a boundary vertex with $m_v>0$, $q_v\le\sum_{e\ni v,\ e\in I_r}l_e/2$. This uses the full Gauss constraint, irrespective of which exterior representations carry that charge.

For each compatible $q$ choose the following alternate *internal* labels. Tile every two-dimensional coordinate layer of the proper even cube by disjoint $2$-by-$2$ sets of vertices, and select the four edges of each square. Off the squares use $l'_e=l_e\bmod 2$. On the four edges of a tile use $l'_e=H+(l_e\bmod2)$, where $H$ is the least even integer at least $2+\max_{v\ {\rm in\ tile}}q_v$. Two tile edges meet at each vertex. Their spins have sum at least $H\ge q_v$ and differ by at most $1/2$. Every other internal spin is zero or $1/2$. If the two tile spins differ, the parity of the preserved total spin requires at least another $1/2$ from the other internal spins or $q_v$. Thus at each vertex the largest spin is at most the sum of the others, and the total spin is an integer. The $SU(2)$ tensor product contains a singlet under exactly these two conditions, by repeated Clebsch–Gordan decomposition. This proves $m_v(\boldsymbol l',q)\ge1$. In the full torus all $q_v\le2$; take $l'_e=4+(l_e\bmod2)$ on every bond. The six incidence spins per vertex satisfy the same two singlet conditions. This last replacement works also on an odd torus.

The replacement energies satisfy $E'_r\le C\beta r^3+C S_r$. In fact the charge at every proper tile vertex is at most two in the interior or bounded by the sum of its at most six incident internal spins on the boundary. The Bessel upper and lower bounds give $u_{H+1}\le C(1+\sum_{\rm tile\ collar}u_{l_e})$ by bounding the finite label sum by its number of terms times its maximum. Each boundary-incident bond appears in at most two tiles. The full-torus replacement has bounded energy per bond. Also $\prod_vm_v(\boldsymbol l,q)\le\prod_{e\in I_r}(l_e+1)^4$: bound each dimension by the product of all local dimensions, use $2q_v+1\le\prod_{e\ni v}(l_e+1)$ for compatible $q$, and count both ends. Thus for any fixed $\delta>0$ the original multiplicity costs at most $e^{\delta E_r+C_\delta\beta r^3}$. This is a conservative bound even before the time root.

In the normalized original trace use $N$-factor Schatten Hölder to replicate the fixed internal label projection at each kinetic time. In symbols, $Q(\boldsymbol l)^N\le \operatorname{Tr}_{\rm phys}[(P_{\boldsymbol l}T P_{\boldsymbol l})^N]/Z_m$. Compare both traces to the detached transfer at the stated local cost. At each compatible $q$ the alternate $\boldsymbol l'(q)$ has at least one singlet and the same exterior trace. Summing these alternate contributions over $q$ is bounded by the *same* full detached ordinary partition: the complementary irrep sectors are disjoint, including when two choices of $q$ produce identical internal labels. No estimate of a static-charge partition relative to its singlet sector is needed. Taking the time root gives

$$
Q(\boldsymbol l)\le
\exp\!\left[C_\delta\beta r^3-(1-\delta)E_r+C S_r\right].
$$

## Summing the first inexpensive boundary

Choose nested proper cubes of side $2,4,\ldots$ strictly less than $N$, centered so the fixed target bond lies in the first cube; the next step is the whole torus. When $N$ is odd the last proper cube has side $N-1$. One may specify consecutive integer coordinate intervals $[-r+1,r]$ relative to a translated origin before wrapping. Boundary-incident bonds of a new proper cube lie outside the internal-edge set of its predecessor, even if one endpoint lies in that predecessor. Thus $S_r\le E_r-E_{r-1}$, with $E_0=0$, and the assertion also holds at the final step with $S_r=0$.

For each label assignment with $u_{l_e}\ge h$, choose the first step with $S_r\le\eta E_r$, using a fixed $\eta>0$ small enough that $C\eta<1/8$ in the preceding bound. Such a step exists by the final box. Every previous step has $E_j>E_{j-1}/(1-\eta)$. Since $E_1\ge h$, at the selected step $E_r\ge c_0 h(1-\eta)^{-r}$, with $c_0=(1-\eta)^2$ sufficient. Use $\delta\le1/8$ in the fixed-assignment bound and reserve one quarter of $E_r$ for summing the internal labels. This costs at most $(C(1+\sqrt\beta))^{|I_r|}\le e^{C'\beta r^3}$. The contribution of step $r$ is at most

$$
\exp\!\left[C''\beta r^3-c_1h(1-\eta)^{-r}\right].
$$

The finite constant $\sup_{r\ge1}r^3(1-\eta)^r$ permits a choice $h\ge A\beta$ that absorbs the first term uniformly. Summing over $r$ is bounded by $Ce^{-ch}$ since $(1-\eta)^{-r}\ge1+\eta r$. All events in this stopping argument concern commuting one-time bond labels. The comparison labels may depend on the exterior irreps because they are used inside a positive trace bound, after fixing the original internal labels.

For $l\le A'\beta$, $l(l+2)\le C_{A'}\beta l\log(1+l/\beta)$ at $l\ge1$. Its physical mean is bounded by $C_{A'}\beta$ by the original pressure estimate. For $l>A'\beta$ choose $A'$ large enough that $u_l\ge A\beta$ and sum against the exponential tail just proved. This proves the claim on every signed-mass thermal torus, including odd $N$. In particular, at the hard cutoff $L=\lfloor A'\beta\rfloor$ the one-time discarded second moment is at most $Ce^{-c'\beta}$, with arbitrarily large fixed $c'$ obtainable by increasing $A'$. The original-time derivative decomposition then bounds both unmodified full canonical current components in separated two-point functions at all Euclidean separations with disjoint lattice supports. It also bounds the magnitude of the signed local electric clover-square contact by $C/\beta$. The proof establishes no supersymmetric Ward cancellation, mass tuning or continuum convergence.

## Macroscopic transfer gaps at a logarithmic representation cutoff

On $g^2=K_0/\log N$ choose $L=\lfloor A'\beta\rfloor$ and let $P$ project all spatial bonds to $l\le L$. The one-slice union bound gives $\epsilon=\operatorname{Tr}_{\rm phys}((I-P)T^N)/Z_m\le 3N^3 C_b e^{-b\beta}$. For any specified power, $A'$ can be fixed large enough that $\epsilon$ decays faster than that inverse power of $N$. Put $S=PTP$, extended by zero, and $Z_P=\operatorname{Tr}_{\rm phys}S^N$. Time replication gives $1\ge Z_P/Z_m\ge(1-\epsilon)^N$. The upper inequality follows from compression min–max. On a normalized positive-eigenvalue vector $Se=\lambda e$ one has $\langle e,Te\rangle=\lambda$ and $\langle e,T^{N/2}e\rangle\ge\lambda^{N/2}$ by scalar Jensen for the spectral measure. Hence $\operatorname{Tr}T^{N/2}S^{N/2}\ge Z_P$ and $\|T^{N/2}-S^{N/2}\|_2^2\le Z_m-Z_P$.

For any real $1\le d\le N/2$ let $p=N/d$, $X=T^d$ and $Y=S^d$. The same scalar argument gives $\langle e,(X+Y)e/2\rangle\ge\lambda^d$ and then $\langle e,[(X+Y)/2]^p e\rangle\ge\lambda^{dp}$. Summing the inequalities yields $\|(X+Y)/2\|_p^p\ge Z_P$. The Schatten Clarkson inequality for $p\ge2$ therefore gives

$$
\|T^d-S^d\|_{N/d}
\le 2^{1-d/N}(Z_m-Z_P)^{d/N}
\le 2 Z_m^{d/N}(N\epsilon)^{d/N}.
$$

For a direct proof of the trace inequality, let $C,D\ge0$ and $q=p/2\ge1$. Each sum of the largest $k$ eigenvalues of $C\oplus D$ is at most the sum for $C+D$: take the span of the maximizing spectral subspaces of the two summands; its dimension is at most $k$ and its projection dominates both individual projections. Taking maxima after subtracting $k a$ gives the corresponding trace inequality for $(x-a)_+$. Integrating against $q(q-1)a^{q-2}\,da$ gives $\operatorname{Tr}C^q+\operatorname{Tr}D^q\le\operatorname{Tr}(C+D)^q$ for $q>1$; at $q=1$ it is equality. Apply this to $C=|X+Y|^2,D=|X-Y|^2$, use $C+D=2(|X|^2+|Y|^2)$, then use the Schatten $q$ triangle inequality and scalar convexity. This proves $\|(X+Y)/2\|_p^p+\|(X-Y)/2\|_p^p\le(\|X\|_p^p+\|Y\|_p^p)/2$, as used above.

For $d>N/2$ at large $N$, split $d$ into two equal gaps: telescoping and Hölder give at most $4Z_m^{d/N}(N\epsilon)^{d/(2N)}$. Thus for a fixed number of literal original transfer marks, with each intervening unmarked gap at least $\eta N$ for fixed $\eta>0$, every gap substitution costs a positive power of $N\epsilon$. The original marked operators have polynomial $\|W\|_N/Z_m^{1/N}$ along this trajectory by the [full original source estimate, §6](README.md). Keep each $W$ intact, telescope the gaps, and apply Schatten Hölder with exponents $N/d$ for the gaps and $N$ for the one-step marks. The resulting trace error divided by $Z_m$ is bounded by a fixed polynomial times $(N\epsilon)^{\eta/2}$. In the all-compressed trace each nonempty gap supplies $P$ on both ends, producing precisely $PWP$. Replacing the normalizer by $Z_P$ costs at most a polynomial times $N\epsilon$. This proves any prescribed inverse-power accuracy with $A'$ chosen for the fixed marks, macroscopic separation, and requested power. The argument does not claim that a fixed number of lattice steps between sources gives this accuracy at the logarithmic cutoff.

## Two disjoint original sources at equal or adjacent times

Let $P$ now denote the Gauss projector on the full kinematic Hilbert space. For a complete ordered same-slice Grassmann polynomial $O$ let $F[O]$ be its coherent slice insertion, $F=F[1]$ the Fock density, $v$ the spatial Wilson weight and $K$ the kinetic convolution. The polar decomposition $G=(vF)^{1/2}K^{1/2}=U T^{1/2}$ gives

$$
T_O=G^\dagger H_O G=T^{1/2}\widetilde H_O T^{1/2},
\qquad H_O=F^{-1/2}F[O]F^{-1/2},
\qquad \widetilde H_O=U^\dagger H_O U .
$$

The unitary $U$ commutes with $P$. The thermal mean is $\langle X\rangle=\operatorname{Tr}(PT^NX)/Z_m$. The box estimate above and the single-generator commutator estimate imply, for each original skew endpoint derivative $D_x$ on a temporal leaf at $x$,

$$
a_x=Z_m^{-1}\operatorname{Tr}(PT^{N-1}D_x^\dagger T D_x)\le C\beta .
$$

For a magnetic leaf at $x$, write $F_x$ for its based curvature component. In the polar spatial-slice state its squared modulus has mean at most $C/\beta$. Intermediate colored maps act on the kinematic space with $P$ only on the outside of the trace. [Squared generator, magnetic moments and polar transfer](current_review.md)

At equal time use the single coherent map of the complete two-row polynomial in its Grassmann order. For two magnetic leaves its relative matrix has pointwise norm at most $C|F_xF_y|$. The positive spatial marginal and Cauchy–Schwarz give the bound $C/\beta$. For one electric and one magnetic leaf include the magnetic coefficient in $H_O$. Both $\langle\widetilde H_O^\dagger\widetilde H_O\rangle$ and $\langle\widetilde H_O\widetilde H_O^\dagger\rangle$ are at most $C/\beta$. The two terms $D_xT_O/\beta$ and $T_OD_x/\beta$ have normalized trace moduli at most $\sqrt{a_x C/\beta}/\beta$, by Hilbert–Schmidt Cauchy–Schwarz. This step differentiates neither the magnetic coefficient nor the two gluino rows. [Joint coherent source rule, Eqs. (3)–(4)](../stage35_followup_20261124/sources/wilson_source_compatibility.md)

For two electric leaves at equal time the two-row $H_O$ has uniformly bounded norm. Disjoint marked bonds have zero derivative contact. In units of $1/\beta^2$, the four placements are

$$
D_xD_yT_O,\qquad D_xT_OD_y,\qquad
D_yT_OD_x,\qquad T_OD_xD_y .
$$

Each middle trace has modulus at most $\|H_O\|\sqrt{a_x a_y}$ after normalization. For the outside placements use

$$
D_xD_yT_O=D_xT_OD_y+D_x[D_y,T_O],
\qquad
T_OD_xD_y=D_xT_OD_y-[D_x,T_O]D_y .
$$

Since $[D_y,K^{1/2}]=0$, the differentiated multiplication is

$$
[D_y,T_O]=G^\dagger H'_yG,\qquad
H'_y=(D_y\log v)H_O+
F^{-1/2}D_y(F[O])F^{-1/2}.
$$

The spatial mean of $|D_y\log v|^2$ is at most $C\beta$ by the spatial staple estimate. For constant canonical rows the exact coherent map gives, with its original CAR signs, finitely many ordered terms $c_{\rm L} F c_{\rm R}^\dagger$, with $c_{\rm L},c_{\rm R}$ products of boundedly many annihilation rows. The derivative acts only on $F$. Each normalized derivative term factors as

$$
(F^{-1/2}c_{\rm L}F^{1/2})
(F^{-1/2}(D_yF)F^{-1/2})
(F^{1/2}c_{\rm R}^\dagger F^{-1/2}).
$$

The outer factors have uniform operator norms by the relative canonical-row estimate and multiplication. The middle factor has uniform norm by the finite-rank single-bond derivative estimate. Hence both squared thermal norms of $U^\dagger H'_yU$ are at most $C\beta$. The normalized trace of $D_x[D_y,T_O]$ costs at most $\sqrt{a_x C\beta}$, by pairing $T^{1/2}D_x^\dagger T^{(N-1)/2}P$ with $(U^\dagger H'_y U)T^{N/2}P$. The adjoint order gives the same bound for $[D_x,T_O]D_y$. This proves the equal-time estimate $C/\beta$ after the electric prefactor. All differentiations can be evaluated on finite representation truncations and passed to the fixed-cutoff smooth kernel by its factorial spectral decay. [Temporal leaf kernels and the common-slab derivative identity](../wilson_temporal_clover_sources/operator_review.md)

At adjacent original time centers, two temporally marked sources with disjoint supports have distinct bonds on their common kinetic slab. There the two original kernel derivatives factor, so the product of the original source transfers is exact. In particular the shared-slab term has precisely the order $T_{O_x}D_xD_y T_{O_y}/\beta^2$. Decompose each single electric transfer into its physical left or right kinetic insertion and its half-transfer spatial commutator as in the original-time calculation. The two squared thermal norms of each resulting physical insertion, including its prefactor, are at most $C/\beta$. Each actual insertion time differs by at most one half-step from its source center. At center separation one, both cyclic transfer gaps are nonnegative for $N\ge3$. At a zero gap ordinary thermal Cauchy–Schwarz applies, and at a positive gap the energy-basis weighted arithmetic–geometric mean gives the same bound. Reversing the cyclic order across the antiperiodic seam preserves the modulus. At center separations from two to $N-2$ the marked kinetic slabs are distinct from the start.

Thus for every original pair of fixed bare curvature–gluino current or probe components $A(x),B(y)$ with disjoint lattice supports,

$$
|\langle A(x)B(y)\rangle_m|\le C/\beta=Cg^2/4,
\qquad \beta\ge4,\quad |m|\le1/2592,\quad N\ge3 .
$$

A shared-bond insertion requires its explicit second-derivative contact. The disjoint-source estimate is uniform at the cutoff and does not establish the supersymmetric Ward cancellation.

For completeness the same-time derivative contact can itself be bounded with the two gluino rows retained. On a shared bond write $U$ for the central spatial link and $V$ for the adjacent spatial link in temporal gauge. The imaginary quaternion part $q$ in the opposite endpoint frame obeys

$$
q(U^{-1}V)=\operatorname{Ad}_{U^{-1}}q(VU^{-1}),
\qquad
q(V^{-1}U)=\operatorname{Ad}_{U^{-1}}q(UV^{-1}) .
$$

Move this adjoint matrix into the central two-row coefficient so both derivatives on the shared bond are taken in the same frame. Its norm and first bond derivative are bounded. The symmetric two-derivative formula then adds $1/(4\beta)$ times the central kinetic insertion $q_0 K$ after contraction of the two frame components, where $q_0$ is the real quaternion part. Each symmetric double derivative is covered by the commutator proof above with $D_xD_y$ and $D_yD_x$ in their indicated orders. The extra derivative of the adjoint matrix contributes a bounded relative matrix. In the scalar contact the two-row source contracted via this frame matrix is gauge invariant and has bounded relative matrix $H_O$. Write $q_0 K$ here for the kernel multiplication. As a convolution it equals $R_eK$, and on bond spin $l/2$,

$$
R_e(l)=1+\partial_\beta\log\lambda_l
=\frac{l}{\beta}+\frac{I_{l+2}(\beta)}{I_{l+1}(\beta)},
\qquad
0\le R_e(l)\le 1+l/\beta .
$$

The ratio bound follows from the successive Bessel ratio estimate above. The box moment gives $\langle R_e^2\rangle\le C$. A trace with mark $R_eT_O$ or $T_O R_e$ is a normalized physical two-operator trace with relative time gap $1/2$ or $N-1/2$, and operators $R_e$ and $\widetilde H_O$. The energy-basis inequality bounds its modulus by $\sqrt{\langle R_e^2\rangle}\,\|H_O\|$. The complete additional same-time contact is therefore at most $C/\beta$ also for coincident gluino centers. The one-slice coherent map fixes the coincident Grassmann signs. Adjacent shared-bond contact traces involve two distinct coherent slices and are outside this extension.
