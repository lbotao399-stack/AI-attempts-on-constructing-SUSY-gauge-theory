# One twisted plane on the two-link lattice

[Step 30](main.tex) · [Periodic index proof](index-four.md) · [Vacuum comparison in the notes](../n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md)

At every finite side $N$ and for every gauge field in the plaquette
range of the [index proof](index-four.md), the one-plane twist in
Step 30 has

$$
\nu=\operatorname{Tr}\gamma_5(1-D)\in4\mathbb Z .
$$

Both massless partition functions are strictly positive in the
orientation fixed at mass one. The last calculation below compares
the **free fermion factors** as $N$ increases. It gives no lower
bound on the interacting ratio after removal of the cutoff.

## One reference field cancels the center sign

Call the physical ensemble A. In the comparison ensemble P the
gluino is periodic in spin. On the covering lattice the link field
is conjugated on going through a period by
$\Omega_0=\mathrm i\sigma_1$ and $\Omega_1=\mathrm i\sigma_2$ on axes
$0,1$, with $\Omega_2=\Omega_3=1$. Here $\sigma_1,\sigma_2$
are the first two Pauli matrices. Their anticommutation makes the two
conjugations commute. Require $\|U_p-1\|\le 2^{-30}$ for every **lifted**
fine plaquette. The [cutoff](cutoff.md) allows this choice.

Take the two-link product $V$ starting at the odd fine site. On a matter
edge crossing a seam, use the two matrices $g=V\Omega_\mu$ and
$h=\Omega_\mu$. Elsewhere use $g=V$ and $h=1$. Thus $h$ describes
the same twist at the trivial field. The adjoint of $g$ is the
physical transport of P including its boundary condition.

On going round a square, move the seam matrices to the right through
the intervening links. Each move conjugates the next link into the
correct sheet. The reference product $h_p$ is central, equal to $-1$
precisely on a square crossing both twisted seams. The two products obey

$$
g_p=V_p h_p,\qquad
\|g_ph_p^{-1}-1\|=\|V_p-1\|\le 4\cdot2^{-30}=2^{-28}.
$$

At $N=1$ write $V_i$ for the two-link product at the unique matter
site in direction $i$. The lifted and folded loops are

$$
\begin{aligned}
V_p&=V_i(\Omega_i V_j\Omega_i^\dagger)
   (\Omega_j V_i^\dagger\Omega_j^\dagger)V_j^\dagger,\\
g_p&=(V_i\Omega_i)(V_j\Omega_j)(V_i\Omega_i)^\dagger(V_j\Omega_j)^\dagger
   =V_p(\Omega_i\Omega_j\Omega_i^\dagger\Omega_j^\dagger).
\end{aligned}
$$

The four fine plaquettes are compared on the cover before the
endpoints are identified. Bounding $\|g_p-1\|$
by this number at the seam would be incorrect.

Use the real four-dimensional space of quaternions represented by
matrices $P=\left(\begin{smallmatrix}z&-\bar w\\w&\bar z\end{smallmatrix}\right)$
with squared norm $|z|^2+|w|^2$. The mixed transport is

$$
P\longmapsto gPh^\dagger,\qquad
g_p P h_p^\dagger=V_pP .
$$

The action is orthogonal. Its complexification acts on all complex
two-by-two matrices. Its plaquette error is at most $2^{-28}$.
For conjugation by $g$ the error is at most $2^{-27}$, and for
conjugation by $h$ it is zero. All three Wilson kernels therefore
have squared gap at least $1-30\cdot2^{-27}$ by the
[commutator proof](regulator.md#3-the-lower-bound-without-a-square-root-loss).

## Compare the ranks before reducing modulo four

For a link action write $r$ with a subscript for the number of
positive Wilson eigenvalues including spin and sites. Let $r_{g,h}$
refer to the mixed action, $r_{\mathrm{Ad}\,g}$ and
$r_{\mathrm{Ad}\,h}$ to the traceless adjoints and $r_{\mathbf 1}$
to one singlet. We claim

$$
r_{\mathrm{Ad}\,g}+r_{\mathrm{Ad}\,h}+2r_{\mathbf 1}=2r_{g,h}.
$$

On the enlarged periodic lattice of side $3BN$, $B=384$,
apply [the simplex construction](index-four.md#a-slowly-varying-pair-of-doublets)
to **two copies of the mixed transport**. It only uses real dimension
eight, preservation of the norm, and the plaquette bound $2^{-28}$.
Multiplication on either side preserves the independent uniform
directions at the vertices of any one simplex. The probability bound
$9375/64^4$ and the simultaneous choice therefore apply unchanged.
Transporting a convex combination to the lower corner costs at most
$6B^2 2^{-28}$, leaving its norm greater than $101/8192$. The
edge error is at most $2/B+3B\,2^{-28}$. After normalization the
pair of quaternionic matrices $P_0,P_1$ changes by less than $3/7$
under mixed transport along any edge.

For the two matrix arguments $v,w$ use the same map as in the
[periodic calculation](index-four.md#the-eight-dimensional-comparison),

$$
(v',w')=K(P_0,P_1)(v,w)
=(vP_1+P_0w,\,-P_0^\dagger v+wP_1^\dagger).
$$

The cross terms cancel in the squared norm by cyclicity of trace.
Thus $K$ is unitary for a unit pair, and the norm of its change equals
the norm of the change of the pair. The needed covariance now has
**two** independent group elements. Direct multiplication gives

$$
\begin{aligned}
(gvg^\dagger)(gP_1h^\dagger)+(gP_0h^\dagger)(hwh^\dagger)&=gv'h^\dagger,\\
-(gP_0h^\dagger)^\dagger(gvg^\dagger)+(hwh^\dagger)(gP_1h^\dagger)^\dagger
&=hw'g^\dagger .
\end{aligned}
$$

The input contains the two adjoints and two singlets. The output contains
two equivalent complex mixed actions. On two-by-two matrices the adjugate
is linear, unitary for the Hilbert–Schmidt norm and satisfies
$\operatorname{adj}(hw'g^\dagger)=g\operatorname{adj}(w')h^\dagger$.

The two spin projections on one axis are orthogonal and commute with
the mixed transports. Thus conjugation by the sitewise $K$ compares
the kernels within $4\cdot3/7=12/7$ in norm. The straight segment
stays invertible since its distance to the nearer endpoint is at most
$6/7<\sqrt{1-30\cdot2^{-27}}$.
The ranks agree on the cover. The edge actions used here are periodic
matrices after folding in the seams. Decomposition into Bloch phases,
then continuous removal of the phases within the gap, multiplies every
base rank by $(3B)^4$. Cancel this integer from the rank equality.

The flat reference adjoints commute. In the three Pauli directions their
two seam signs are $(+,-),(-,+),(-,-)$. Each free momentum has two
positive eigenvalues, hence $r_{\mathrm{Ad}\,h}=6N^4$ and
$r_{\mathbf 1}=2N^4$. The mixed action has a real orthonormal basis.
In that basis use [the real spin matrix](../formal/overlay/Paper/Symmetry.lean)
$J=\operatorname{diag}(\mathrm i\sigma_2,\mathrm i\sigma_2)$. It obeys

$$
J\overline{\gamma_\mu}=\gamma_\mu J,\qquad
J\overline{\gamma_5}=\gamma_5 J,\qquad J\bar J=-1 .
$$

Complex conjugation followed by $J$ therefore commutes with the
Hermitian Wilson kernel and squares to $-1$. Each eigenspace has even
complex dimension. Indeed a unit vector and its image are orthogonal
by antiunitarity, and the orthogonal complement of the pair is
invariant. In particular $r_{g,h}$ is even. This proves

$$
\boxed{\nu=6N^4-r_{\mathrm{Ad}\,g}
       =16N^4-2r_{g,h}\in4\mathbb Z .}
$$

The flat reference with the required sign is essential. This proof
does not apply to twists with nonzero product of complementary
plane fluxes. It uses no continuum index theorem.

## Strict positivity at finite cutoff

The adjoint links including the seams are real orthogonal. The
[charge conjugation and sign calculation](sources.md#why-the-denominator-is-nonzero)
therefore holds in P as in A. The Pfaffian divided by its value at mass
one is nonnegative at zero mass. At the field with all lifted links one,
each adjoint color in P has a minus sign on at least one axis. In A
every axis has a minus sign. Thus no color admits zero momentum.
The [free symbol](november.md#gap-locality-and-the-free-pole)
has no other zero. Both ratios are strictly positive on a neighborhood
of that field. Every fine plaquette there can be kept inside the open
set where the cutoff is positive. This neighborhood has positive product
Haar measure, proving $Z_A>0$ and $Z_P>0$ for every finite real coupling
parameter $\beta$.

The size of the neighborhood need not be uniform. Neither
$r=\lim Z_P/Z_A>0$ nor $r\le1$ follows from this proof.

## What the two free Pfaffians contribute

Hold the links fixed at one. The calculation in this section concerns
the ratio of the two fermion integrals there. The partition functions in Step 30 require a gauge integral on each side.

In the notation of the [free Wilson symbol](november.md), put
$\omega(p)=\sqrt{b(p)^2+S(p)}$ and let
$u(p)=(1+b(p)/\omega(p))/2$. The eigenvalues of $D(p)$ form
a conjugate pair counted twice, allowing coincidence at corners.
The product of the pair is $u(p)$. Thus the spin determinant
is $u(p)^2$. The mass-one orientation takes the positive square root of
the **full** determinant. Each color contributes exactly one factor of
$u(p)$ per momentum.

A minus seam sign gives a momentum shift $1/2$, a plus sign shift zero.
For the tuple of shifts $\alpha$ the finite logarithm per color is

$$
\sum_{\substack{n\in\{0,\ldots,N-1\}^4\\\text{momentum grid}}}
 \log u\left(\frac{2\pi(n+\alpha)}N\right).
$$

The numbers of shifted directions in P are $1,1,2$. In A they are
$4,4,4$. In particular, none of these grids meets the logarithmic
singularity at zero.

### Removing the singularity

Subtract the periodic function

$$
-\int_1^\infty
 \sum_{\substack{m\in\mathbb Z^4\\\text{periodic images}}}
 e^{-t|p+2\pi m|^2}\frac{dt}{t}
$$

from $\log u(p)$. The difference has integrable distributional
derivatives through order five. To see this, near zero use

$$
u(p)=\frac{S(p)}{2\omega(p)(\omega(p)-b(p))},\qquad
S(p)=|p|^2+\sum_{\substack{\mu=0,\ldots,3\\\text{axes}}}
       (\sin^2p_\mu-p_\mu^2).
$$

The denominator is smooth, with value four. For derivative order
$j\le5$ the last sum is bounded after differentiation by
$C_j|p|^{4-j}$ on the punctured unit ball, by Taylor's formula.
The derivatives of $\log(S(p)/|p|^2)$ are therefore bounded by
$C_j|p|^{2-j}$, including order zero. For $s=|p|^2$, the derivative
of $-\int_1^\infty e^{-ts}\,dt/t-\log s$ is $(e^{-s}-1)/s$, smooth
at zero. All other images are smooth there. At order five the worst
power is $|p|^{-3}$ in dimension four. Integrating by parts on the
complement of a ball of radius $\epsilon$, the worst boundary term
is bounded by $C\epsilon^3\epsilon^{-2}$ and tends to zero.

For a nonzero Fourier mode $k$, integrate five times in a coordinate
with $|k_\mu|\ge |k|/2$. The Fourier coefficient of the difference
is bounded by $C|k|^{-5}$. This is summable. Summing on the grid
selects only modes $k=Nl$, with phase $e^{2\pi\mathrm i l\cdot\alpha}$
and multiplicity $N^4$. The zero mode cancels in a comparison of two
grids. The remaining error has absolute value at most

$$
2C N^4\sum_{\substack{l\in\mathbb Z^4\setminus\{0\}\\\text{Fourier modes}}}
 |Nl|^{-5}\le C'/N .
$$

### The limit is strictly between zero and one

For a single shift $a=0,1/2$ use the one-dimensional Gaussian sum
$\theta_a(s)$ over the momentum lattice. Computing its Fourier
coefficients as a periodic function of $a$ gives

$$
\theta_a(s)=\sum_{\substack{n\in\mathbb Z\\\text{momenta}}}
 e^{-4\pi^2s(n+a)^2}
=\frac1{\sqrt{4\pi s}}
 \sum_{\substack{m\in\mathbb Z\\\text{Fourier modes}}}
 e^{-m^2/(4s)}e^{2\pi\mathrm i m a}.
$$

Indeed the intervals $n+[0,1]$ unfold the coefficient into the
Gaussian integral on the line. In particular
$\theta_0(s)>\theta_{1/2}(s)>0$ for $s>0$ by the odd modes.

In the subtracted integral the grid and all its periodic images
enumerate each integer momentum once. Substituting $s=t/N^2$ shows
that the logarithm of the free P to A ratio differs by at most $C'/N$
after enlargement of the constant from

$$
-\int_{1/N^2}^\infty
 \left(2\theta_{1/2}\theta_0^3+
       \theta_{1/2}^2\theta_0^2-3\theta_{1/2}^4\right)(s)\,\frac{ds}{s}.
$$

The bracket is strictly positive. For $0<s\le1$ the Fourier series
bounds it by $C s^{-2}e^{-1/(4s)}$, since every difference contains
at least one odd Fourier mode. For $s\ge1$ the momentum series bounds
it by $C e^{-\pi^2 s}$ since every grid has a half shift. Taking the
lower endpoint to zero gives a finite strictly negative logarithm.
Exponentiation proves the claim, and the positive finite factors at
the remaining small sizes give a uniform positive lower bound for the
free ratio. At $N=1$ each allowed momentum is a nonzero corner and the
ratio is exactly one.

### A finite check of the spin multiplicity

At $N=2$ let $m$ count the shifted axes and $k$ the unshifted
axes at momentum $\pi$. The shifted axes all have momenta
$\pm\pi/2$, so $S=m$ and $b=m+2k-1$. The multiplicity is
$2^m\binom{4-m}{k}$. Raising $u(p)$ to this multiplicity, taking
the product over $k$ and using the three shifts on each side gives

$$
\frac{4325}{10000}
<
\left.\frac{\text{fermion factor of P}}{\text{fermion factor of A}}\right|_{U=1,\,N=2}
<
\frac{4326}{10000}.
$$

[The integer check](check_finite.py) encloses each square root
between consecutive multiples of $10^{-9}$ and uses rational bounds
throughout. Using a determinant in place of the Pfaffian would square
this ratio.
