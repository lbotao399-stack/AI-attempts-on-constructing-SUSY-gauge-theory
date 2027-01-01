# A periodic vacuum bound and a small-box formula in bare units

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. On $T$ of [Action rate](action-rate.md)
let $b_N$ be the **ordinary** compensated empty integral in
the same scalar convention as the pair $S_N$. We prove
\[
       e^{-C n^4(1+\log n)}\le b_N\le e^{C n^4}.                  \tag{1}
\]
In particular $\log b_N=o(x)$ on those reference boxes.
The lower estimate needs no marked comparisons. In §3
we use the additional physical transmission hypotheses of
[Strip pair §3](strip-pair.md) or [Periodic rows](periodic-rows.md).
We do not assume any positive lower limit for a supersymmetric
partition function.

## 1. A background tending to zero with the lattice mesh

Use the real unmarked inputs of Action rate §§1,3, including
the fixed-constant per-site scalar estimates there. On the
nearly flat patch use the projection and displacement estimates
of [Periodic band §3](periodic-band.md), and the unmarked
regular error of [Terminal four §4](terminal-four.md).
In particular the relative excitation norm of the nonstationary
exponential minus one is $o(1)$, in the specified slot norm,
before evaluating the determinant. This follows with
$n^4 w_0=o(1)$ and the exponentially small same-list changes
as there. Keep $h$ above the site cost below. Use the
nonnegative marginal for the ordinary preparation.

Set $\tau=n^{-1/2}$, $\alpha=\tau/n$. Center the link
balls of radius $n^{-4}$ at the true periodic constant links
\[
       U_j^c=\exp(\alpha T_j),\quad 1\le j\le3,\qquad U_4^c=1 .
\]
All plaquette chords are $O(n^{-3})$ by the commutator and
telescoping. Thus all selectors are good. This patch can
use **fixed** parameters as $x$ grows. We check the needed
gap and site estimates directly since a result for a fixed
nonzero $\tau$ would not imply them.

Use $D=P_+F+P_-(1-F)$ for the stationary projection $F$,
and $D_c$ for the free symbol transported along its paths
at $U^c$, with all displacements periodized. The assumed
exponential path moments, the curvature comparison and the
stationary displacement give
\[
           \|D-D_c\|_{2\to2}\le C_L n^{-2}.
\]
Indeed the row and column errors for the stationary graph
are at most that amount by [Band (1)](../mass_gap_20261227/gap_twisted_band_dec27.md).
The free transport change of a path of length $j$ costs
at most $C j n^{-4}$. A full-period curvature read need
only be bounded since its coefficient has exponential decay
in $n$. This use of the estimates is uniform over the
ball and over fine depths.

The transported matrix $D_c$ is diagonal in momentum.
At nonzero $p$ its perturbation of the free block has
norm at most $C\alpha$ by the first path moment.
Since $|p|\ge2\pi/n$, its smallest singular value
is at least $c|p|/2$ for large $n$. At zero the block is
\[
              \frac{\alpha}{2}\sum_{j=1}^3
                       \gamma_j\,\operatorname{ad}T_j+O(\alpha^2)
\]
up to the transport sign. The linear transport of each
path counts its **net** displacement, hence uses precisely
the free derivative $i\gamma_j/2$. The second moment bounds
the remainder by differentiating a product of unitary links
twice along the real angle interval. By Periodic band §1
the leading block has least singular value $\alpha/2$.
Consequently the inverse costs at most $C n^{3/2}$ in
operator norm and at a unit site coordinate $e$ satisfies
\[
 \max(\|D_c^{-1}e\|_2^2,\|(D_c^*)^{-1}e\|_2^2)
       \le C n^{-4}\left(n^3+\sum_{p\ne0}|p|^{-2}\right)
       \le C'.                                                       \tag{2}
\]
The first inequality uses the unitary discrete Fourier
transform. The shell of integer radius $k$ has $O(k^3)$
points and costs $O(n^2 k)$ in the sum. The formerly flat
mode contributes only $O(1/n)$.

Inverting $1+D_c^{-1}(D-D_c)$ now costs at most two,
since its perturbation has norm at most $C_L n^{-1/2}$.
Use the corresponding left multiplication for the adjoint
inverse too. Thus $D$ has minimum singular value at least
$c n^{-3/2}$ and satisfies (2) with a larger constant.
The site constant can be chosen before $h$, delaying $n$
as necessary. In particular $F$ has the rank of $P_+$
since both chiral projection maps in $D$ must be bijections.

## 2. Restoring the positive integral

As in Band (8)–(10), the graph over the entire plus space
has bounded row and column Euclidean norms by (2) and
normality of $D$. More explicitly the graph map from plus
to minus is $P_-D^{-1}P_+$, since $D^{-1}$ takes plus
to the occupied subspace and there $D=P_+$. Thus both
site estimates apply directly. The shifted coordinate
slots have norm at most a fixed constant by the exterior
creation and contraction inequalities. Use the absolute
row bounds on the initial projections as in Band for
projected slots. With $h$ above that constant, all
nonstationary excitations cost at most half the positive
determinant for large $x$. The paired determinant is at
least $(c n^{-3/2})^{6n^4}$ by polar decomposition of
the graph frame as in Band (9), now with no missing slots.

On this patch the direct and transported squared costs
together are $O(x n^4 n^{-6})=O(n^4)$. Indeed
$x/n^6\to0$. The classical corrections and loop cost
have the same bound by absolute sums. The remaining real
scalar costs at most $C n^4$ in absolute logarithm, in the
fixed-constant version of Action rate. Restore the determinant
and restrict Haar integration to these balls. This gives
\[
 b_N\ge \tfrac12(c n^{-12})^{4n^4}
                (c' n^{-3/2})^{6n^4}e^{-C n^4}.
\]
The exterior of the patch cannot lower this bound.
The upper estimate is Action rate §1 with the absorbable
real action corrections and the same fixed per-site bounds.
This proves (1). If one only has the alternative $o(x)$
scalar errors of that note, add those errors in both
logarithms. The conclusion $\log b_N=o(x)$ persists.

## 3. The periodic ratio and its exponential rate

For each sufficiently large **fixed** reference $x$,
use the common bare data and ordinary periodic spin and
links at $d=n a_0$. Suppose in addition that the joint
limits give $s=b\,\xi_2$ by either transmission argument
above. For the paired route, the empty reading must also
be returned to the ordinary one. This is
[Paired density (3) and §3](paired-density.md) at level zero,
with fixed terminal volume and uniformly bounded terminal
pairing. Its error tends to zero in the first limit.
The pair uses [Moving pair (1)](moving-pair.md). No division
is made in either comparison.

Let $m_+$ denote precisely the centered unweighted
[bare mark](bare-calibration.md). For disjoint unit-integral
profiles covered by the transmission, the following
ordinary small-torus observable has a definite limit
\[
 \boxed{\displaystyle
 \lim_{\rm ordered}\frac{3a^2}{\mathsf b^2}
    \frac{\int_{T,\nu=4}\sum_{o,p}
       f(ao)g(ap)m_+(o)m_+(p)\,d\mu_T}
         {\int_{T,\nu=0}1\,d\mu_T}=\xi_{\rm uv}.}                   \tag{3}
\]
The ordering refers to the cutoff and the large AP
selecting period. The small period stays fixed. Indeed the
expression is $3S_N/(\mathcal C_0^2 b_N)$ by Bare calibration
(2) and the index rule. The ordinary compensator cancels.
Equations (1) and (5) of Bare calibration together with the
lower bound (1) here allow division on every selected
subsequence. At any joint accumulation point the ratio is
$3\xi_2/\mathcal C_0^2=\xi_{\rm uv}$. Boundedness and
subselection at fixed $x$ therefore give (3) even when
the unnormalized readings themselves have several limits.
There is no equality of the two microscopic spin measures.

If positivity is obtained at one fixed reference and the
transmission holds for the subsequent choices of $x$ on
the same original selected limit, every joint accumulation
value $s(x)$ satisfies
\[
       \log s(x)=-2\pi^2(x-x_*)+2\log x+
        \log\frac{A^6\xi_{\rm uv}}{3h^4}
         +O\big(n^4(1+\log n)+\delta_x\big),\qquad
       \lim_{x\to\infty}-\frac{\log s(x)}x=2\pi^2 .                 \tag{4}
\]
Use Bare calibration (6) and the bounds (1), with fixed
initial data. The displayed error may exceed the logarithmic
term. For the **ratio** $s/b$ it reduces to $2\delta_x$
in absolute value. This matching upper exponent is a
consequence of the common physical square identification.
It does not bound the probability of all charge-one patches
by a classical action minimization. The analytic hypotheses
of transmission and the actual value in (3) remain necessary
for a physical determination.

[Checks](test_np_periodic_vacuum.py) exercise the shrinking
angle, the contribution of the zero Fourier mode and the
two sector normalizations.
