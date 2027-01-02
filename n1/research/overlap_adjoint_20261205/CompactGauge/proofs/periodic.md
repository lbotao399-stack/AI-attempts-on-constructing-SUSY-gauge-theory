# Periodic comparison without a magnetic period

## The constant spin modes

Work on one simply connected simple reference. Use A
for its four antiperiodic spin returns and P for four
periodic spin returns, both with **ordinary periodic
links**. P will occur only in a ratio and in
unnormalized insertions. Keep the A fit, all masks,
both unmarked shifts and the A coefficient of every
subtraction. Use the schedules with $p$ extra initial
steps from [the analytic comparison](vacuum.md).
We prove the needed small-box lower estimate also
when the center of the simple group is trivial.

Choose the principal compact $\mathfrak{su}(2)$
in the simple algebra. Here is a construction with
the usual coroots $H_i$ and root vectors $E_i,F_i$
for the simple roots $\alpha_i$, satisfying
$[E_i,F_j]=\delta_{ij}H_i$ and $E_i^*=F_i$.
The sum $H$ of the positive coroots has
$\alpha_i(H)=2$, since simple reflection permutes
the other positive coroots. Write its positive
coefficients in the simple coroot basis as $c_i$.
For $E=\sum_{\substack{i\\\mathrm{simple\ roots}}}\sqrt{c_i}E_i$
we have $[E,E^*]=H$, $[H,E]=2E$. Take the three
skew generators $X_i$ obtained from
$(E+E^*)/2,(E-E^*)/(2i),H/2$ by multiplication by
$-i$. They have the ordinary cyclic brackets.
The adjoint representation has no spin zero under
them. Indeed commuting with $H$ forces a Cartan
element by positivity of root height, and commuting
with $E$ then kills each simple-root value. All its
spins $j$ are integers since the eigenvalues of
$\operatorname{ad}H$ are even.

With $\sigma_i$ the Pauli matrices and
$J_i=i\operatorname{ad}X_i$ on the complex adjoint,
the matrix
$$
 \sum_{\substack{1\le i\le3\\\mathrm{spatial\ axes}}}
     \sigma_i\otimes J_i
  =(\boldsymbol J+\boldsymbol\sigma/2)^2
                     -\boldsymbol J^2-3/4
$$
has eigenvalues $j,-(j+1)$ on spin $j+1/2,j-1/2$,
of multiplicities $2j+2,2j$. The least singular
value is at least one. The octet has $j=1,2$,
giving eigenvalues $1,-2,2,-3$ with multiplicities
$4,2,6,4$. No group exponent table is necessary.

For any fixed $K$ take the first $kK$ boxes with
first ratio $R_*=3^k$. At terminal size
$n=n_0 3^i\le C_K x^{1/8}$ put $\tau=n^{-2}$.
Use constant links $\exp(\tau X_i)$ on the
three spatial axes and identity on the fourth.
They have face chord at most $C\tau^2$ by the
group commutator. Allow a chord ball of radius
$x^{-1}$ at **every** terminal link. All caps and
order-zero good tests hold since
$\tau^2\le x^{-1/2}$ and $S_x$ eventually exceeds
all fixed powers of $\log x$. The connection itself
need not be flat.

Apply [the projection formula](history.md) at the
constant links. More precisely first use the
translation-invariant covariantized projection with
constant links, before stationary graph dressing.
At zero momentum its change from the free minus
projection has plus-to-minus off-diagonal singular
values at least $\tau/2-C\tau^2$. Indeed the
first derivative is obtained one axis at a time.
For just one constant axis diagonalize its adjoint
holonomy and shift each momentum by the corresponding
eigenvalue times $\tau$, up to the common orientation
sign. This follows for each transported Fourier path
and for the spectral projection by functional calculus.
Use $\partial_i P(0)=i\,\mathrm{chir}\,\gamma_i/2$.
On the chiral block the three spatial gammas give
the Pauli matrices with one common unit phase.
The preceding spectrum gives the assertion. Two
absolute path moments give the uniform quadratic
error, also for the projection correction to an
involution. Equivalently an ambiguity in ordering
two path steps costs $O(\tau^2)$. When parametrizing
its range from the free range by the polar isometry
of their restriction, the plus projection has the
same first derivative since at zero the free plus
compression is zero. At nonzero momenta its least
singular value is at least $c|p|-C\tau\ge c|p|/2$
on the centered periodic mesh, by the free formula.
All constants here are uniform in the depth and
the finer order history by the terminal strip estimate.

## The determinant on the whole chart

The graph dressing is incorporated in the occupied
columns for the determinant. In fact
$\bigwedge(1+C_{\rm gr})$ of [the graph formula](frame.md)
has that precise effect, and the first stationary
graph begins with a curvature. Its norm on this
chart is $O(\tau^2+x^{-1})$ by the summed path
bounds of [the stationary rows](history.md). An
exponentially small winding term is within this
bound. Changing the constant links anywhere inside
the chart changes the undressed projection by
$O(x^{-1})$ in both sums. Parametrize by a second
polar restriction. Thus the change of the entire
compressed matrix from the constant undressed
one costs $C(\tau^2+x^{-1})$. By the min-max
inequality each of its singular values is at least
half the corresponding lower bound at the constant
links for sufficiently large $x$.

The logarithm of the absolute determinant is at
least $-C n^4$. Indeed each zero-mode entry costs
$C+2\log n$ and there are $2d$ of them, with
$d$ the dimension of the simple algebra. For the
others sum $|\log(c|p|)|$ by shells, using
$C(nr)^4$ modes below radius $r\ge2\pi/n$.
The paired determinant has positive orientation by
the quaternionic frames. In particular no division
by a periodic free vacuum has occurred.

For the conjugation of the remaining excitation
exponential the two site costs of the graph over
plus are bounded independently of $n$. At the
constant undressed links their squares cost at most
$$
 C n^{-4}\left(\tau^{-2}+
       \sum_{\substack{p\ne0\\\mathrm{periodic\ momenta}}}|p|^{-2}\right)
 \le C' .
$$
On perturbing and dressing, the inverse identity
changes the compressed inverse by at most
$C\tau^{-2}(\tau^2+x^{-1})\le C'$ in operator
norm. The change on the other factor of the
graph costs at most $C\tau^{-1}(\tau^2+x^{-1})$.
This proves the two site bounds on the whole chart,
including the old projected site creators and
removers by their absolute path sums. In fact
$C_{\rm gr}$ maps occupied to empty and the remaining
excitation generators use only empty creators
and occupied removers, so they commute with this
graph exponential. Include these fixed costs in
the choice of the first slot weight. The uniform
part of the bounds is fixed before the initial
weak-coupling delay. Dependence on $K$ in the
perturbation only affects this delay since
$n^4/x\le C_K x^{-1/2}$.

The change of the relative pairing by the remaining
regular terms is at most
$\exp(C n^4 w_0)-1\le1/2$, with the P winding change
included by [the summable comparison](sectors.md).
This last comparison allows the periodic seam since
a path seeing the changed spin sign must wind.
No exceptional set is assigned on the terminal good
chart. Its scalar expense besides $u_0$ is bounded
by $C_x n^4$ by the classical action and both
stationary scalar bounds. Its Haar probability
is at least $(c x^{-d})^{4n^4}$. The original empty
marginal after integrating the terminal instructions
is nonnegative on the complement, since the
probability transitions preserve the filled bra
and the original periodic Pfaffian is nonnegative.
Thus with $V_0=n^4$
$$
 D^P_{i,N}=e^{-u_0}\mathcal Z_P\ge e^{-M' V_0}
       \qquad(0\le i<kK).
                                                                    \tag{1}
$$
Here $M'$ may depend on $x,K$ but is independent
of all depths and added initial stretches. The
choice $\tau=n^{-2}$ pays the isolated origin
while remaining small enough for the curvature
test. A chart centered at the periodic identity
would have a singular compression.

## Ratios and integrated insertions

On the complex disk of [the fit](fit.md), $|D^P_{i,N}|\le
e^{M V_0}$ after increasing $M$. Use exactly the
[short-lift comparison](sectors.md), including the
sum of the unmarked winding costs with volume
$V_s$, since a change of the spin return is an
orthogonal transition and local terms agree.
The proof there bounds absolute sums on the
complex disk. A protected box has the same
holomorphic coordinates before and after the
transition. The upper bound also follows by
including the P seam as a sign on each crossing
in those expansions. By normal-family compactness
take limits $D_i,D_i^P$ at each fixed side and
all initial stretches on a common depth sequence.
The A limit is nonzero as a function by
[the maximum bound](vacuum.md). On the real
interval away from its zeros,
$$
        0\le r_i=D_i^P/D_i\le1 .
$$
For the upper inequality apply [the empty cut](cut.md)
successively on the four axes, changing only the
temporal exit sign on the two exterior channels.
This is a unitary on that exit with the common
spatial signs. The [heat comparison](comparison.md)
has the same fit and exponential error
$2^{-N/4}e^{C A_t}$ with $A_t=o(N)$, since only
spin windings change and at this fixed parameter
the A deficit is bounded at this side. The
inequality extends by removal of the real zeros
of the denominator in the analytic quotient.

Use $\omega_A$ for the normalized reference on
this torus. Write $w_P$ for the P evaluation in
units of the A vacuum and $\mathfrak D=w_P-r_i\omega_A$.
Choose a real parameter with $D_i>0$. All local
identities of [the shell calculation](inversion.md)
hold on supported balls in A. Their insertion
identities with the **same numbers** hold in
$w_P$. In fact a change in an incident array
or scalar with a distinguished small difference
carries
$$
 C (x_s H_s)^C e^{-c(n_s/b_s)^{2/3}} K_N M_{s,N}^{-1/20}
$$
per root by the proof of (1) of [the reduction](reduction.md).
The remaining scalar sum including $V_s$ is
$O_{D_0}(K_N H_N^{-1/20})$. The multiplier is
bounded on the A detecting systems. The original
row identities are exact in P as well. This
transfers the number times the actual remaining
P word without any need for $r_i\ne0$.

Let $m_i$ be the coefficient of $t^\mu$ in
the mean of $\bar Q_{\dot\beta}J_{\mu\alpha}$
using (3) of [the current calculation](line.md)
in intermediate units. This coefficient multiplies
the integral of the inner test by translating
the annulus on overlapping balls and returning
the plateau by conservation. Proper signed symmetry
gives just this one tensor. The coefficient of the
opposite order agrees. In relative coordinates
apply both divergences to the same two-current
distribution. On the other ordering the odd
reversal and reversal of the relative derivative
cancel. Terms of first derivative order in the
double divergence are the two constants acting
on the same first Taylor jet, so they agree.
Take $e_i=-m_i$, and use the A-centered $\Theta$.
The P value of the shell on one $J$ is zero
since the complementary plateau $1-f$ is a
permitted periodic spin test disjoint from $J$
where it is nonzero. Thus on taking $\mathfrak D$
the numerical terms disappear and the
[mixed identity](multiplet.md) leaves, on summing
the inner test over a partition of unity,
$$
        \mathfrak D(\Theta_{\mu\nu}(1))
             =r_i e_i D_0^4\,\delta_{\mu\nu}.                      \tag{2}
$$
Both improvement derivatives vanish on the constant
test. This calculation uses only boxes at fixed
physical side and the same microscopic parameters.
It does not require an extremal periodic state.

[The polynomial check](../checks/periodic.py) uses a
weight basis and verifies $K^2+K=j(j+1)$ for the
Pauli contraction $K$. The spin-zero negative control
has zero matrix. This supplements the decomposition
on an arbitrary simple ideal.
