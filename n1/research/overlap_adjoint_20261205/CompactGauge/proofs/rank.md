# Which local labels are detected at positive separation

## The free equations and the rank bound

Use the enlarged one-position space $\mathcal V_{\bar w}$ of
[the interior test](short.md), first on all the simple copies.
Write $\mathcal N$ for the subspace whose field minus its mean
vanishes against all words of these labels on mutually separated
supports. Test all profiles including that of the field.
Use the connected-group invariants in a parallel frame. For the
component-invariant theory use the projection of the whole word,
also for the reflected test of a non-invariant constituent.
Equivalently restrict everything to the invariant subspace for
a single invariant label. Define $\mathcal N^0$ by the same tests
in [the free comparison](wick.md).

In the normalization of that comparison,
$$
 \operatorname{dist}\left(
 E_q^{-1} B_q^{-1}\mathcal L_{q,r}\mathcal N,\mathcal N^0
 \right)\longrightarrow0,
 \qquad \dim\mathcal N\le\dim\mathcal N^0.                         \tag{1}
$$
Use the supremum of distances of unit vectors of the first space
to the second. Indeed take convergent orthogonal projections of fixed rank.
Approximate every vector in the image of the limit by its
projections. For each remaining label take its $e_q$ at the
same level and use the separated factorization on the first
field. The free mean is zero and the comparison error tends to
zero. On profile indices use
$a_q^{|\gamma|}\partial^\gamma f^{(q)}
 =(\partial^\gamma f)^{(q)}$. The scalar $a_r^4$ does not
affect a subspace. For [the central product](factors.md)
take the corresponding finite invertible change there first.
All tests of tensors needed for (1) are allowed since the
comparison is equivariant and the matching reflected tensor
is invariant after averaging the pair. A direct sum of open
frames can be tested by the sum of the squared norms of its
orthogonal components.

Here are the precise free relations. Use $\partial^0_\mu$ for
total differentiation in the linear jets and $\psi$ for the
spin field in field order. In the following list only the
displayed profile index $\gamma$ acts on the external test.
Take the equations on every color summand with a covariant
polynomial multiplier $P$ in the dual color slot, put on the
right with its indicated parity. Keep homogeneous blocks
in constituent count and total weight. Use the closed
curvature coordinates throughout. The relations spanning
$\mathcal N^0$ are
$$
\begin{aligned}
 &(\partial^0_\mu v,\gamma)+(v,\gamma+e_\mu),\\
 &(\partial^\alpha(\gamma\cdot\partial\psi)\cdot P,\gamma),
 \qquad (\partial^\alpha(\operatorname{div}F)_\nu\cdot P,\gamma),\\
 &(\operatorname{div}F)_\nu=
 \sum_{\substack{\mu\\\mathrm{Euclidean\ axes}}}\partial_\mu F_{\mu\nu}.
\end{aligned}                                                      \tag{2}
$$
Each vanishes on separated Wick words by integration by parts
or differentiation of the free kernels.

Conversely move the profile derivatives onto the polynomial.
Reflect a test in the positive open half with time coordinate
four. At nonzero spatial frequency $k$ put $r'=|k|$ and
$\hat k=k/r'$. The reflected scalar kernel has factor
$e^{-r'(t+s)}/(2r')$ by inversion of $-\partial_4^2+(r')^2$.
For curvature the two surviving modes are $p\wedge e$ with
$p=(k,ir')$ and $e$ a spatial polarization orthogonal to $k$.
The time and longitudinal contributions cancel, since
$p\wedge(\hat k,0)=-i p\wedge e_4$ and the time sign is negative.
The two transverse modes have positive coefficient $2l$ in
the simple slot units. For spin take the reflected point first
and Fourier exponent $ik\cdot x$ on the spatial difference.
Applying $C\gamma_4$ to the field-order propagator gives
$$
 e^{-r'(t+s)} C(1+i\gamma_4\slashed{\hat k})C^{-1}.
$$
It is twice a rank-two orthogonal projector times the exponential.
Using $\overline{\gamma_\mu}=-C\gamma_\mu C^{-1}$ gives on
the ket the kernel of $-\slashed{\hat k}+i\gamma_4$.
The free central fields have the same ranges with their
positive kinetic factors. Reversal cancels the permutation sign
in the alternating powers.

Thus the reflected norm is the integral of squared polarized
amplitudes, orthogonal for different contents. Vanishing for
all tests implies vanishing on every nonzero mode tuple.
Indeed use a countable dense set of tests first, then continuity
in local polarization frames. The profile transform is nonzero
on some bump at each tuple. Independent positive dilations of
the momenta separate all homogeneous orders, counting the
extra power of momentum for each curvature.
The two momentum signs give complementary spin ranges, and
the powers $(k\cdot x)^m$ span homogeneous polynomials on the
spatial plane. These Cauchy data determine all the spin jets
by solving for $\partial_4\psi$. Electric and magnetic
data are divergence free, with time derivatives prescribed
by spatial curls preserving both divergences. Combining the
two signs isolates each type of transverse data. A dual
homogeneous vector polynomial annihilating those data obeys
$k_i u_j=k_j u_i$. Since the coordinate polynomials are
coprime it is $k$ times a scalar polynomial, the dual
divergence. Hence the modes span precisely the solution jets.
In bases adapted to those linear subspaces the kernel on the
symmetric and exterior polynomial algebra is the ideal of
the linear equations. Average the multipliers with the
open dual color slot over the given compact group. This proves
(2) with no assumption of a classical field equation in the
interacting theory.

At order $m$ per color the multiplicities on solutions are
$4\binom{m+2}{2}$ for spin and
$2(3\binom{m+2}{2}-\binom{m+1}{2})$ for curvature, by the
spatial data just described. Divergence is onto by integrating
in one spatial variable. In a single simple copy let
$\delta=1$ for type $A_r$ with $r\ge2$, and $\delta=0$
otherwise. In the [radial count](marks.md) the even space
through weight four before removing the profile redundancy
has dimension $6+4\cdot6+64+21=115$. On solutions the
independent dimension is $6+4\cdot12+21=75$.
For odd fields through $9/2$ the corresponding dimensions are
$$
\begin{aligned}
 24+4\cdot24+4\cdot20+16\cdot6+20+4\delta&=316+4\delta,\\
 24+4\cdot16+12\cdot6+20+4\delta&=180+4\delta .
\end{aligned}
$$
The removed dimensions are $40$ and $136$ respectively.
Both invariant cubics of the octet are included, giving
$320-136=184$. For arbitrary products take symmetric and
alternating powers with all multiplicities, Haar project in
each simple color and apply the component projection on the
required word. Exactness on invariants follows by averaging a
preimage. On solution jets an element killed by the projection
is absent from the invariant count, not an equation of an open
component.

## Two non-null blocks and a conserved direction

On one simple ideal of dimension $d$, use six antisymmetric
spin pairs and the $24$ curvature-spin products, contracting
the colors with their metric. For $x$ the first point minus
the second let $n=x/|x|$, $R=1-2nn^T$. Off zero the two
line kernels in [the slot units](wick.md), in field order,
are
$$
 K=-\frac{\slashed n C^{-1}}{\pi^2|x|^3},
 \qquad H=\frac{2l\bigwedge^2R}{\pi^2 |x|^4}.
$$
Indeed differentiate $2l/(4\pi^2|x|^2)$ once at either end
and alternate in the two curl planes. The connected matrices
are $-d\bigwedge^2 K$ and $d H\otimes K$. The first minus
comes from moving the third slot next to the first.
At $x=-r'e_4$ we have $C\gamma_4 K=1/(\pi^2(r')^3)$.
The reversal of the pair cancels the minus, and the curvature
reflection acts by $\bigwedge^2R$. Thus the reflected matrices are
$$
 \frac{d\,1_6}{\pi^4(r')^6},\qquad
 \frac{2ld\,1_{24}}{\pi^4(r')^7}.
$$
The octet coefficients are $8,48$. On an orbit sum multiply
by its number of copies. The two weights have no lower
simple component of their parity. Their nondegeneracy
therefore holds in the physical hierarchy by (1).
Arbitrarily many independent states follow by choosing
distinct positive times $t_i$. The matrix $(t_i+t_j)^{-p}$
for $p=6,7$ is strictly positive by the integral of the
exponential products against $u^{p-1}du/\Gamma(p)$ on
the positive line. Small smooth supported bumps preserve
this. Apply [the adjoint](positive_limit.md) and the separated
comparison at large interior $q$. Their finite Gram matrix
then has the same rank.

In the signed permutation type of the supercurrent take
$$
 S_\mu=\sum_{\substack{i<j\\\mathrm{planes}}}
        F_{ij}\cdot\gamma_i\gamma_j\gamma_\mu\psi,\qquad
 T_\mu=\sum_{\substack{\nu\\\mathrm{axes}}}
        F_{\mu\nu}\cdot\gamma_\nu\psi .
$$
The orbits according as the plane contains $\mu$ or not
give precisely these two independent coefficients by
[the channel count](channels.md), on each interacting
copy. On free solutions $\operatorname{div}S=0$ by the
Clifford product, Bianchi, Maxwell and the spin equation.
For $i<4$ the other divergence paired with $F_{4i}\cdot\psi$
at displacement $e_4$ is
$$
 d\sum_{\substack{\mu,\nu\\\mathrm{axes}}}
     H_{\mu\nu,4i}\gamma_\nu\partial_\mu K
  =\frac{2ld}{\pi^4}(-3\gamma_i\gamma_4-\gamma_4\gamma_i)C^{-1}
  =-\frac{4ld}{\pi^4}\gamma_i\gamma_4 C^{-1}.
$$
Here $\pi^2\partial_\mu K=-(\gamma_\mu-4\delta_{\mu4}\gamma_4)C^{-1}$
in the orthonormal frame at this point. This detects either
chirality, with fixed separated smooth profiles by continuity.
If an interacting combination is conserved on all separated
tests in this block, write its unit direction at $q$ as
$\sigma_q S+\tau_q T$. By (3) of [the matching](wick.md)
the comparison change on this block is a common multiplier
$t_q\sqrt{\beta_q}h_q$ up to $O(\epsilon_q^2)$.
After cancelling the dimensional factors the chosen tests give
$|\tau_q|\le P_q^C\epsilon_q$. Two independent conserved
directions would contain the pure $T$ direction at each $q$.
Thus there is at most one such line per simple block. This
criterion does not prove its existence.
