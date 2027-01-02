# Can a scalar make finite evolution equal the occupied state?

[Step 5](main.tex#L171) · [Finite evolution](fock.md#the-exact-finite-time-integral) · [The adjoint change of pairing](ported-terms.md#the-action-on-an-auxiliary-field-changes) · [Exact tests](check_finite_column.py)

**No, even at identity links.** The [adjoint hypothesis](../formal/edits/YM/CF/Vp929/Ledger/Year.lean.json)
called **ExactTop** requires equality for every matrix acting on the
exterior algebra. Two norm-one matrices already contradict it. This
tests the adjoint port. In the [November SU(5) integral](chiral-source.md#the-integral-before-division)
the pairing still depends on the frame.

## Two readings at one field

Use the [paired spin basis](fock.md#which-pairing). Let $|0\rangle$
be the empty wedge and $\Omega_+$ the unit wedge with every positive
spin slot occupied. To read a vector $v$ insert an operator $A$ and
take $\langle\Omega_+,A v\rangle$, with the inner product linear
in the second slot. Take first $A=1$, then
$A=|\Omega_+\rangle\langle 0|$. The second reading is the empty
coefficient.

At fixed links the adjoint [pairing](../formal/edits/YM/CF/Matter/Pair.lean.json)
is constant in every auxiliary draw. The evolution depends only
on the links. Thus in the [finite-time integral](../formal/edits/YM/CF/Chaff/Mite.lean.json)
all frame-dependent terms multiply the same vector. Write $s$ for
their scalar integral, including any further link-dependent factor.
For $u$ the finite evolution time and $H_W$ the Hermitian Wilson kernel,
the two readings are

$$
 s\langle\Omega_+,\Gamma(e^{uH_W})\mathcal P(J_{\rm spin})\rangle,
 \qquad s .
$$

Indeed the creation exponential $\mathcal P$ has constant term one,
and $\Gamma$ acts as the identity on degree zero. This argument allows
complex weights. It does not require a nonzero frame integral.

For the [initial density](../formal/overlay/Paper/Flow.lean#L35-L40),
let $v_P$ be the unit wedge filling the positive spectral subspace
of $H_W$. Its gauge factor multiplies the two readings

$$
 \langle\Omega_+,v_P\rangle,\qquad 0 .
$$

The gap and $\operatorname{Tr} H_W=0$ imply a nonempty positive
subspace. At identity links the gauge factor is positive and the
first reading is nonzero. In fact the matter momenta are
$p_i=(2k_i+1)\pi/N$ modulo $2\pi$, with $k_i$ the momentum labels
at period $N$. The [free compression](chiral-source.md) has eigenvalue

$$
 \frac{\omega(p)+k(p)}{2\omega(p)},\qquad
 k(p)=-1+\sum_{i\ {\rm axes}}(1-\cos p_i),\qquad
 \omega(p)^2=k(p)^2+\sum_{i\ {\rm axes}}\sin^2 p_i .
$$

Its vanishing requires all sines zero and $k(p)<0$, so $p=0$,
excluded by the seams. Identity links also avoid every positive
plaquette threshold. Matching the empty reading forces $s=0$,
contradicting the first reading. Continuity of the occupied
projection and the strict cutoff inequalities give the same
contradiction in an open neighborhood of identity links.

The argument uses the [initial vector on the allowed set](occupied.md),
with the size and regularity hypotheses there. It does not assume
any convergence theorem or divide by a gauge-field vacuum. The
[postulate](../formal/overlay/YM/SU5/FiniteGaugeData/LocalLimit/Positivity.lean)
appears downstream. None of the [checked steps](verification.md) imports it.

## The least error over all scalars

For regular links take one Wilson eigenvalue $h_j$ per quaternionic
pair, as in [the exterior product](fock.md#the-exact-finite-time-integral).
Write $T=\operatorname{Tr}(H_WP)$ for the sum of the positive eigenvalues
with multiplicity, where $P$ projects onto their eigenspaces. After
extracting $e^{uT}$ write $v=e^{-uT}\Gamma(e^{uH_W})\mathcal P(J_{\rm spin})$.
Flipping pair $j$ costs $e^{-2u|h_j|}$. Orthogonality gives

$$
 \langle v_P,v\rangle=1,\qquad
 \|v\|^2=\prod_{j\ {\rm eigenpairs}}(1+e^{-4u|h_j|}).
$$

For any complex $s$,

$$
\begin{aligned}
 \sup_{\|A\|\le1}|\langle\Omega_+,A(v_P-s v)\rangle|^2
 &=\|v_P-s v\|^2\\
 &=1-2\operatorname{Re}s+|s|^2\|v\|^2\\
 &=1-\|v\|^{-2}+\|v\|^2|s-\|v\|^{-2}|^2 .
\end{aligned}
$$

The first equality follows by mapping the normalized difference
to $\Omega_+$ with a rank-one operator. A zero difference needs no
test. The least squared error for the unit occupied vector is therefore

$$
 \boxed{1-\prod_{j\ {\rm eigenpairs}}(1+e^{-4u|h_j|})^{-1}.}
$$

The optimal multiplier of the original, unscaled evolution is
$e^{-uT}/\|v\|^2$. Positivity under reflection does not follow from
its positivity as a number. The multiplier depends on both halves.

## How long must the evolution be?

Write $u=u_N\ge0$ and let $N$ tend to infinity. Consider the
[sharp or smooth law](low-modes.md#the-sharp-and-smooth-laws) with
sharp radius tending to zero or smooth coupling tending to zero.
For every fixed $0<\epsilon<1$ the following statements concern the
least squared error above.

| Evolution time | Limit |
|---|---|
| $u\le(1-\epsilon)\log N$ | One in mean for both laws, uniformly on the sharp support |
| $u\ge(1+\epsilon)\log N$ | Zero uniformly on the sharp support |
| $u\ge(1+\epsilon)\log N/\sqrt{19/25}$ | Zero uniformly on both supports |

For the lower estimate choose $\eta>0$ with
$(1-\epsilon)(1+\eta)<1$. A fixed positive fraction of the pairs
satisfy $|h_j|\le1+\eta$ with probability tending to one. To prove
this, apply the normalized trace to a continuous function of $H_W^2$
between zero and one, equal to one near $1$ and zero above
$(1+\eta)^2$. The free momentum integral is positive since
$\omega(0)=1$. For a polynomial of fixed degree the difference from
the free trace is bounded in absolute value by a constant times
the root mean square of the fine plaquette errors, by [sorting each
returning path](valence.md#the-common-trace-limit). Thus the difference
tends to zero in mean, uniformly on the sharp support. Polynomial
approximation on $[0,49]$ proves the continuous case. Markov's
inequality gives the probability statement.

There are $6N^4$ pairs. For $0\le z\le1$,
$z/2\le\log(1+z)\le z$. The indicated fraction therefore gives a
lower bound for $\log\|v\|^2$ by a positive constant times
$N^{4-4(1-\epsilon)(1+\eta)}$, tending to infinity. The error is
bounded by one, so the same limit one holds in mean.

For the other two rows use $\log\|v\|^2\le6N^4 e^{-4ud}$.
The [commutator estimate](ported-terms.md#the-wilson-gap-carries-over)
allows $d=\sqrt{1-240t}$ at sharp radius $t$ and
$d=\sqrt{19/25}$ on either support. In the second row
$(1+\epsilon)\sqrt{1-240t}>1+\epsilon/2$ eventually.

## The transition on flat links

On a flat torus the adjoint holonomies commute and are unitary.
Simultaneously diagonalize them. Each color gives a grid in
$[-\pi,\pi]^4$ translated by a constant twist, with both signs of
the energy and two spin states per sign. Counting half the spin-color
multiplicity gives six pairs per momentum on average. For fixed real
$c$ take

$$
 u=\log N-\tfrac14\log\log N+c .
$$

Then uniformly in the holonomies,

$$
 \boxed{\lim_{N\to\infty}\log\|v\|^2
 =\frac{6 e^{-4c}}{(2\pi)^4}\int_{\mathbb R^4}
   \exp\!\left(-\sum_{i<j\ {\rm axis\ pairs}}x_i^2 x_j^2\right)d^4x .}
$$

Indeed $\omega^2=1+2\sum_{i<j\ {\rm axis\ pairs}}(1-\cos p_i)(1-\cos p_j)$.
Replacing $\log(1+z)$ by $z$ here costs at most
$3N^4 e^{-8u}$, using $0\le z-\log(1+z)\le z^2/2$.
For the grid average of $u e^{-4u(\omega-1)}$ the difference
from the torus integral with measure $d^4p/(2\pi)^4$ is bounded by
$4u^2\sup|\nabla\omega|$ times the cell diameter $4\pi/N$.
Both errors vanish, and $N^4e^{-4u}/u\to e^{-4c}$.

Set $p=u^{-1/4}x$ in the integral. Then $u\,d^4p=d^4x$ and

$$
 4u(\omega-1)=\frac{8u}{\omega+1}
 \sum_{i<j\ {\rm axis\ pairs}}(1-\cos p_i)(1-\cos p_j)
 \longrightarrow\sum_{i<j\ {\rm axis\ pairs}}x_i^2 x_j^2 .
$$

Since $\omega\le7$ and $1-\cos p_i\ge2p_i^2/\pi^2$, the exponent
before the minus sign is at least $4/\pi^4$ times the last sum.
Where the largest absolute coordinate is $r\ge1$, integration in
the three remaining coordinates is bounded by the full Gaussian
integral $(\pi^5/4)^{3/2}r^{-3}$. This gives an integrable bound
even along the coordinate axes. Dominated convergence proves the box.

These estimates use **all** exterior matrices at each cutoff.
[Step 5](reflection.md#inputs-still-needed-in-step-5) fixes a finite
family of physical insertions and divides after gauge integration.
Neither the lower bound for all tests nor the upper bound for the
optimally rescaled state decides that step.
