# Preserving a microscopic region and obtaining a partner

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a2f5e495fa70bd728daa44368b9b78a4747fb44e).

Use [Faces](faces.md) and [Spectrum](spectrum.md). Radii in this
note are in lattice units, using the Euclidean distance on a lift.
The precise statement needed is as follows.

**Lemma.** Consider admissible fields with a ball of radius $3s$
and a fixed-width neighborhood lifting injectively, $s\to\infty$.
Assume the total deficit of the positive faces meeting this ball
is at most $27/4-\eta$ for some fixed $\eta>0$. Assume also that
the deficit of the faces meeting $s\le |x|\le 2s$ tends to zero.
Let $n=32\cdot3^j$ with $s=o(n)$. There cannot be unit chiral
spinors supported in $|x|\le s/2$ satisfying
$$
                           n\|Dw\|_2=o(1).                           \tag{1}
$$
Here $D$ is the original physical half-overlap. We need
$n\exp(-c s)=o(1)$ for each fixed $c>0$ and the original period
large enough for the indicated lift. Neither a bound on the
original total action nor an index assumption on the original
background is made.

## 1. Cutting the connection on a sphere

Use the construction of
[Cubical Index, through (2)](../overlap_adjoint_20261205/cubical_index_action.md)
on the original links. In the ball this gives a smooth connection
with exactly those edge transports. On a unit cube $K$ the curvature
obeys
$$
               \sup_K |F|^2\le C\sum_{p\subset K}E_p .                \tag{2}
$$
This follows from the slab bounds there, or by fixing a tree
frame on a single cube. In that frame each non-tree edge differs
from identity by at most a fixed sum of the face chords, by
sorting paths. All slab formulas are smooth near the flat cube
and its curvature is zero. Away from the flat cube compactness
of the closed collar and the log-chart margins give the bound.
Use a fixed smooth reparameterization for every cube.

It follows that the continuum curvature has squared integral
$o(1)$ on the slightly smaller annulus $1.1s<|x|<1.9s$.
By integration over radii there is
$\rho\in[1.3s,1.7s]$ with
$$
        \rho\int_{|x|=\rho}|F_{\rm tan}|^2=o(1).
$$
After rescaling to the unit three-sphere this is precisely
small squared curvature norm of the boundary connection.

We record the gauge input in detail. A sequence of smooth
$SU(2)$ connections on the unit three-sphere with curvature
tending to zero in $L^2$ has gauges with connection forms
tending to zero in $L^6$. Use K. Uhlenbeck,
[*Connections with $L^p$ bounds on curvature*](https://doi.org/10.1007/BF01947069),
Comm. Math. Phys. **83** (1982), 31–42, local Coulomb gauge
theorem on a ball, in dimension three with $p=2$. Take two
stereographic balls slightly larger than hemispheres with
a fixed overlapping belt, using smaller concentric balls if
needed. The metrics on these charts are uniformly comparable
to the Euclidean ones. The small $L^{3/2}$ condition follows
by Hölder and the resulting $W^{1,2}$ bound gives $o(1)$ in
$L^6$ on both patches. The gauges can be taken smooth on the
smaller patches. Equivalently, approximate the $W^{2,2}$
gauge maps there by smooth maps in $W^{2,2}$, using uniform
convergence and retraction to the group, preserving the
$L^6$ estimate on the transformed forms.
On a fixed connected sub-belt the transition map then has
derivative $o(1)$ in $L^6$ by its gauge equation. By Morrey,
after a constant frame adjustment it is uniformly $o(1)$
from identity. Interpolate its log by a fixed cutoff across
the belt. The derivative of this gauge correction is still
$o(1)$ in $L^6$. This gives the asserted global boundary gauge.

In that gauge let $\alpha$ denote the form on the unit sphere.
Preserve the entire inside connection. Glue on the outside
the radial pullback of $\alpha$ multiplied by a smooth function
of $|x|/\rho$, one near one and zero by $3/2$. The exterior
is written in a single frame. The identification at the sphere
is the chosen boundary gauge. It need not extend through the ball.
Using radial gauge in an inner collar, the joined form is continuous,
piecewise smooth, with normal component zero at the join. The
curvature has no singular measure. On rescaling, its exterior
$L^2$ norm is bounded by
$$
    C(\|F_\alpha\|_2+\|\alpha\|_2+\|\alpha\|_4^2)=o(1)
$$
by the product rule and four-dimensional scale invariance.
Use the exterior flat frame to complete the field on the
$n$-torus.

## 2. Returning to exact lattice links

One cannot estimate a fixed two-dimensional trace by a
four-dimensional integral alone. We use one shared translation
near the join, keeping the core fixed.

Choose a smooth radial cutoff $\lambda$ equal to zero up to
$1.12s$ and one from $1.22s$ onwards, with derivative $O(1/s)$.
On the torus pull back the joined connection by
$$
                   x\longmapsto x+\lambda(x)z,\qquad
                   z\in[-1/2,1/2]^4 .
$$
These maps are diffeomorphisms for large $s$. Sample all links by
parallel transport along the mapped edges. In the fixed core choose
the original vertex frames. In the flat exterior choose the single
flat frame. In between choose any vertex frames, one per vertex.
This produces ordinary periodic links, with no imposed twist.

For a unit square the resulting fundamental chord is bounded
by the integral on the square of the norm of the pulled-back
tangential curvature. This follows by differentiating transport
along successive parallel segments in the square, with the two
ends transported on its sides. All remaining factors are unitary.
The same estimate holds across the join by splitting the transport
variation at the crossing, where the forms agree, or by smoothing
the continuous piecewise smooth form. For translated squares
the integral bound is needed only for almost every translation.

Inside the fixed region retain the original deficits, counted
once. All squares meeting the cutoff transition, including a
bounded-width margin, lie strictly inside the join. Their summed
deficits are $o(1)$ uniformly in $z$ by (2), bounded derivatives
of the maps and bounded multiplicity of nearby cubes. For the
remaining exterior squares integrate first in $z$. Jensen on a
unit square bounds its squared chord by its curvature square
integral. At every fixed pair of square parameters and orientation,
the translated unit four-cubes in $z$ tile with multiplicity one
when all lattice positions are used. The exterior positions here
read only the thin-energy part of the original annulus and the
new exterior. Hence the expected sum of their deficits is $o(1)$.
There is a common translation with this sum $o(1)$. All changed
plaquettes therefore obey the full collar for sufficiently large
$s$. In the untouched region the original collar holds exactly.
The total new deficit is at most $27/4-\eta+o(1)$, and all links
outside radius $3s$ are identity in the exterior frame.

## 3. Obtaining the opposite sign

Use a flat temporal antiperiodic spin sign and periodic spatial
spin signs on this auxiliary torus, as in Cubical Index. The signs
of the original spin field on the core can be matched by a flat
change of frame because the core lifts. The new operator $D'$ on
the core differs from the original on inputs supported in
$|x|\le s/2$ by exponentially small tails. More explicitly, truncate
the binomial series of $|H|^{-1}$ from
[Overlap §2](../mass_gap_d01_localized_overlap_energy_20261229/overlap.md)
at degree $\lfloor s/10\rfloor$. Both remainders are bounded in
operator norm by $C e^{-cs}$ by the common Wilson gap, and all
paths in the polynomial applied to such inputs agree exactly,
with outputs identified on the common ball. Thus (1) would give
a unit chiral spinor with $\|D'w\|_2=o(1/n)$.

By Cubical Index (1)–(2) the index of $D'$ is zero. Indeed the
index is four times an integer, up to sign, and the first
nonzero case costs at least $9\pi^2/5>27/4$. Equivalently use
the integral Chern number in the cubical identification.
The spectrum of $D'^*D'$ respects the two chiralities.
On an eigenspace of height $0<c<1$, the anti-Hermitian part
$(D'-D'^*)/2$ reverses chirality and has squared norm factor
$c^2(1-c^2)$ by $D'+D'^*=2D'^*D'$ and normality. At zero,
the chiral nullities agree by index zero. In fact
$\operatorname{Tr}\Gamma(1-D')$ is the signed nullity
difference, since the paired eigenspaces contribute zero and
$D'=1$ at height one. It is the Wilson sign index by definition.
The minimum principle now gives unit $v_\pm$ of both signs with
$\|D'v_\pm\|_2=o(1/n)$.

## 4. The companion cannot escape into the flat part

Let $D_0$ be the free operator with the same spin signs on the
$n$-torus. It satisfies, uniformly,
$$
 \|D_0^{-1}\|_{2\to2}\le Cn,\qquad
 \|D_0^{-1}\|_{4/3\to2}\le C .                                      \tag{3}
$$
Indeed the squared free height is comparable to
$4\sum_i\sin^2(p_i/2)$ on the momentum cube, by the expansion
at zero and positivity elsewhere in Overlap §3. The momentum
in the thermal direction has magnitude at least $\pi/n$.
For the second bound, take adjoints. The free forward gradient
of $(D_0^*)^{-1}f$ has norm at most $C\|f\|_2$ by the symbol.
Extend the spinor by signed copies to a fixed number of periods
and use a cutoff one on the original period, with Lipschitz
constant $C/n$. The extra gradient is bounded by the first
estimate. Use the rough form of Spectrum (1) on lengths.

Take either $v=v_\pm$. Since $n/s\to\infty$, there are arbitrarily
many disjoint dyadic-scale annuli $b\le|x|\le8b$ with
$10s\le b$ and $8b\le n/10$ (take scales separated by a factor
16). Choose one on which the two-norm of $v$ is $o(1)$. For a
cutoff $\chi$ zero up to $2b$ and one from $4b$, Lipschitz
constant $C/b$,
$$
 D_0(\chi v)=\chi D'v+\chi(D_0-D')v+[D_0,\chi]v .
$$
The middle term and the commutator on inputs off that annulus
are $O(e^{-cb})$ in two-norm, by the same finite propagation
approximation. On annular inputs the commutator is $o(1/b)$
in two-norm by the exponential kernel first moment and the
small two-norm there. Restrict the output to $|x|\le 9b$ and
use Hölder, giving $o(1)$ in $4/3$-norm. Outside this output ball
the two-norm is exponentially small. Apply (3), using $n e^{-cb}=o(1)$.
It follows that $\|\chi v\|_2=o(1)$, in particular the two-norm
outside $|x|<n/20$ tends to zero.

Finally multiply each spinor by a cutoff one up to $n/10$, zero
by $n/5$, Lipschitz constant $C/n$. The commutator on inputs
inside $n/20$ has exponentially small norm, and on other inputs
costs $o(1/n)$. We obtain two spinors of norm $1-o(1)$ in lifting
boxes, with overlap two-norm $o(1/n)$. Each has four-norm at
least $(1-o(1))/n$. This contradicts Spectrum (4) on the sign
selected there, proving the lemma.

Every use of the auxiliary torus is deterministic. The original
measure, source insertions, index and spin signs are unchanged.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
