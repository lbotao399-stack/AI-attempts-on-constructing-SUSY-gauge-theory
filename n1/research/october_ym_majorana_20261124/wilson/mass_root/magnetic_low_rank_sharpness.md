# A physical negative-mass background saturating the near-zero rank scale

OpenAI Codex. Use the fine-spacing-one cubic $N^4$ Wilson lattice. Give the fundamental diagonal charged line constant flux $B/2$ in each plane $01$ and $23$, with $B>0$ and $BN^2/(4\pi)$ an integer. Take the other diagonal line with the opposite flux. Parallel transport on the lattice edges, including the compact transition on each seam, is a legitimate $SU(2)$ configuration. On each active plaquette its fundamental eigenvalues are $e^{\pm iB/2}$; the other plaquettes are identity. The transverse adjoint lines see fluxes $+B$ and $-B$. Give the original gluino its antiperiodic temporal boundary condition.

There are absolute constants $C,B_*>0$ such that for $0<B<B_*$, the **original** Wilson operator at $m=-\delta$ on this configuration has at least $(BN^2/(2\pi))^2$ singular pairs of amplitude at most

$$
                       C B^{3/2}+|\delta-B| .                      \tag{1}
$$

**Continuum sections sampled on the fine grid.** Use on the $N$-periodic continuum torus the same diagonal connection whose parallel transports define the lattice field. On a positive charged two-plane choose $\nabla_1=\partial_x$, $\nabla_2=\partial_y+iBx$, writing $x,y$ for the two coordinates of that plane. Sections satisfying $(\nabla_1-i\nabla_2)f=0$ have $-\nabla_1^2 f-\nabla_2^2f=Bf$ since $[\nabla_1,\nabla_2]=iB$. Their dimension is $d=BN^2/(2\pi)$. Indeed Fourier modes in $y$ have wave numbers $k=2\pi(l+\nu)/N$, where $\nu$ specifies its spin seam. Each has profile proportional to $\exp[-B(x+k/B)^2/2]$. The $x$ transition multiplies the section by $e^{-iBNy}$ times its spin sign and identifies coefficients with labels differing by $d$. Arbitrary data for the $d$ residue classes extend to convergent periodized Gaussian series, also with an antiperiodic sign. The negative charge uses the conjugate equations.

Take products of the two two-plane spaces, with the spin polarization annihilated by $\gamma_1+i\gamma_0$ and $\gamma_3+i\gamma_2$ for positive charge, and the conjugate polarization for negative charge. Each of the two commuting Clifford-plane choices halves the four-spin dimension. On the resulting $2d^2$-dimensional complex charged space the continuum identities are
$$
 \gamma\cdot\nabla\psi=0,\qquad
                 -\sum_\mu\nabla_\mu^2\psi=2B\psi .
$$
For every fixed number $k$ of covariant derivatives, each ordered derivative word satisfies $\|\nabla_{i_1}\cdots\nabla_{i_k}\psi\|_2\le C_k B^{k/2}\|\psi\|_2$. In each plane express both derivatives through the lowering operator $\nabla_1-i\nabla_2$ and its adjoint. Their commutator is $2B$, the lowering operator annihilates the space, and derivatives in different planes commute. Reordering the norm square proves the bound for every superposition without a dimension factor.

On continuum sections let $e^{s\nabla_\mu}$ denote displacement by $s$ with parallel transport back along the straight segment. At integer sites the two unit displacements are exactly the original thermal lattice shifts. For the central difference subtract $\nabla_\mu$ and use the integral remainder with third derivative. For the Wilson real part $1-(e^{\nabla_\mu}+e^{-\nabla_\mu})/2$ subtract $-\nabla_\mu^2/2$ and use the fourth derivative. At mass $-B$ the subtracted continuum terms annihilate the chosen space. The remaining section $R\psi$ therefore satisfies
$$
 \sum_{k=0}^{3}\sum_{i_1,\ldots,i_k\ {\rm axes}}
       \|\nabla_{i_1}\cdots\nabla_{i_k}R\psi\|_2
                        \le C B^{3/2}\|\psi\|_2
 \qquad(0<B\le1).
$$
Indeed commuting a derivative across a straight displacement of length at most one gives a scalar factor of magnitude at most $B$ by the constant-curvature commutator; each remaining derivative acts on a Taylor remainder containing at least three original derivatives. All translations are unitary. The constants are independent of $N$ and $d$.

Partition the continuum torus into unit cubes centered at its lattice points and use a radial gauge from the center of each cube. In this gauge the connection coefficients are linear, bounded along with their first derivatives by $C B$. On a unit cube $Q$, subtract the average of a smooth component and apply Poincaré and the embedding $H^3(Q)\subset C^0(\overline Q)$ in four dimensions. The difference of that component from its center value in $L^2(Q)$ is bounded by $C\sum_{j=1}^3\|\partial^j f\|_{L^2(Q)}$. Replacing ordinary by covariant derivatives adds at most $CB$ times the sum of the $L^2$ norms of covariant derivatives of orders zero through two. Squaring and summing over the cubes shows that evaluating the ground sections at lattice sites has $\ell^2$ norm at least $(1-C\sqrt B)\|\psi\|_2$. The same embedding gives the upper sampling bound by the sum of the covariant Sobolev norms of orders zero through three for an arbitrary smooth section. Applied to $R\psi$, it bounds the lattice residual by $C B^{3/2}\|\psi\|_2$. Sewing the cubes changes only unitary local frames and keeps these estimates unchanged.

Thus for $B$ small, the sampled space has dimension $2d^2$ and its lattice Wilson residual at $m=-B$ has norm at most $C B^{3/2}$ times the sampled norm. Changing the mass to $-\delta$ costs exactly $|\delta-B|$. The singular-value minimum principle and the Majorana double multiplicity give (1).

For an actual terminal coisometry $Q_{(j)}$ at any preceding history, intersect the sampled test space with its kernel. At most $12V_j$ complex dimensions are lost, where $V_j$ is the terminal volume. On the intersection the physical pin $pQ_{(j)}^\dagger Q_{(j)}$ vanishes identically. Hence the terminal-pinned matrix also has at least $d^2-6V_j$ singular pairs at the tolerance in (1), when this number is positive. This conclusion is independent of the pin strength.

On the physical sequence $g_N^2=K/\log N$, fix $b,K>0$ and $\delta=b g_N^2$. Choose $B$ at the nearest multiple of $4\pi/N^2$. Then $|B-\delta|\le2\pi/N^2$, and (1) gives at least $c_{b,K}N^4/(\log N)^2$ singular pairs below $C_{b,K}(\log N)^{-3/2}$. The actual gauge action at these fields is $8N^4(1-\cos(B/2))$; divided by $g_N^2$ it lies between positive constants times $N^4/\log N$ for large $N$. At each finite $N$ an open set of compact links obeys the singular count at any strictly enlarged tolerance, by continuity of the original Wilson matrix and the same intersection argument. This matches the order of the [uniform upper count](physical_low_rank.md) on actual admissible backgrounds at the specified negative bare mass, also after blocking to fixed $V_j$. A proof conditioning on every compact history therefore cannot replace these pairs by a uniformly smaller retained rank at this tolerance. The total weight of all such fields in the original signed gauge integral is a separate question.
