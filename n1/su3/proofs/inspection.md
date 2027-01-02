# Testing a fixed number of regions on many scales

OpenAI Codex, 2027-01-01. Use
[the flag calculation §§2–3](../../research/overlap_adjoint_20261205/overlap_reconstruction_flags_dec27.md),
[the complete blocks §§1–3](../../research/overlap_adjoint_20261205/overlap_reconstruction_tied_dec27.md),
[several levels §§1–3](../../research/overlap_adjoint_20261205/overlap_breaking_multiple_cuts_dec28.md)
and [overlap at equal levels §1](../../research/overlap_e08_same_source_coincidences_20261229/actions.md).
We give the needed estimate **without** any
odd-block gain. Three complete pairs in one
factor can be neutral in this theory.

Write $m_s=M_{0,s}$, $M=m_N$, $y=y_N=x+
33\log M/(4\pi^2)$ in the second history. Fix
the period $d$ and a sufficiently late observing
level $t$. Let $r$ be the first level with
$m_r\ge\exp(y^\tau)$, $0<\tau<1$. For $r\le l<N$
test a deterministic union of a bounded number
of balls of polynomial radius in $y$, by its
indicator $F_l$ of **any** actual flag. Hold their
positions fixed in each estimate. In particular
$y_l\ge c y^\tau$, so for any fixed powers $A,B$
\[
 y^A (C'_j)^B e^{-c'_j S_{y_l}^2}\le e^{-5 S_{y_l}^{3/2}},
 \qquad L_{l+1}^A\le e^{S_{y_l}^{3/2}/2}                         \tag{1}
\]
eventually by orderstep (1), including the smaller
rates there. The price of a *single* failure here
need not pay a fixed power of $M$.

## 1. Signed estimates

Use a total sum over anchors of marked costs with
two moments and six derivatives as in ordinary
§1. Regular scalar increments have short zeros,
the extracted numbers being recorded separately.
At each inspection attach to every packing
entry with assigned set $B$ the factor
$1-z_l{\bf1}_{B\cap D_l\ne\varnothing}$, with
$D_l$ the inspected region and $z_l^2=z_l$.
Multiplication gives $1-z_l F_l$ because the
assigned sets partition the actual flags.
Coefficient one with its sign reversed imposes
a failure. Evaluation at one imposes success.
The absolute sum norm at each radius at least
one is submultiplicative. The unmarked data
stay the constant term.

If $U$ is the incoming total of increments at
these radii before including previously extracted
numbers, the new total at radius one in $z_l$
costs at most $U'=2U+e^{-4 S_{y_l}^{3/2}}$
by orderstep §2 and (1), charging just the hit
at each inspected site. Without inspection
use $U'=U$. For $U'\le y_l^{-1/4}$ the next
increment plus newly extracted number costs at
most $U'/16$. Indeed the linear term, with
no child count, costs $C_j L_l^{-3}$ by ordinary
§1, covering odd terms also. For nonlinear terms
use $U'$ at one input and $U'$ as a hit elsewhere
in extension §2. The price is
$U'\sum_{k\ge1}(p_{l-1} U')^k$, with a fixed
power of the polynomial of orderstep. The bound
also holds for a telescoped difference, absorbing
$k+1$ choices by increasing the polynomial. Take
the ratios and onset for a factor $1/64$ first.

For terms bearing the new $z_l$ this last
one-step estimate can be replaced by
$U'e^{-3S_{y_l}^{3/2}}$. Every such term has
an incoming marked packing entry with a
compulsory failed site. Use the seeded bound
of components §§3–5 and orderstep §2 on its
joint component, keeping one fraction of the
rate before discarding assignments. Follow that
component through the intersection sum and
exclusion restorations, including scalar
extraction. The first sum and the joined sum
can each be rooted once at the required vertex.
In a difference estimate include one additional
distinguished vertex for the difference. This
costs only a geometric change of the series
above and a scale polynomial times
$\exp(-c'_j S_{y_l}^2)$ by (1). This argument
uses no gain for an isolated change of mask.

Raise the new radius after this step to
$e^{2 S_{y_l}^{3/2}}$. The bound contracts
by at least $1/4$ on $U$ plus the new
unmarked inspection cost. Thus total initial
cost $\le y^{-3}$ and a fixed number of
additions $\le y^{-5}$ at arbitrary levels
are allowed. Sum numbers geometrically and
use the finite terminal estimate of jetlimits
§1. Extracting failures on $\mathcal R$ costs
\[
              C_{t,d} e^{-2\mathcal S},
 \qquad \mathcal S=\sum_{l\in\mathcal R} S_{y_l}^{3/2} .            \tag{2}
\]
An initial difference of cost $\eta$ gains an
extra $C\eta$. This holds for the full exterior
density with all history from $t$ retained.
Only the single vacuum division of common §4
was made. For a fixed number of separate hits
at one level one can instead keep separate
idempotents at radius one for signed error
bounds. The fixed additional factors are
absorbed in the same way by enlarging the
late ratios, or expand by inclusion and
exclusion at cost $2^{C N}$ over all levels.

## 2. Absolute estimates on the original history

At a fixed number of levels $s\ge r$ take a
fixed number of ordered blocks of $k$ prescribed
centered letters evaluated at $s$ in a connected
cover of $n$ balls of radius $b_s$. The degrees
and covers can be polynomial in $y$. Allow
also boundedly many individual fine letters.
For failures on any levels as above **except**
the levels of blocks, the integral of the output
norm, with original gauge weight and conditional
laws, divided by the vacuum is at most
\[
 C y^C e^{-2\mathcal S}
              \prod_{\rm blocks} e^{C_0 n}(h_s/D_0)^k              \tag{3}
\]
with any prescribed fixed or pre-ratio $D_0>1$
as below. This time the norm is taken before
averaging the histories.

Pull each letter to the microscopic end with
the actual column there, and use variation (2)
with all these rows and all output lines. They
need not be orthogonal. On each positive factor
sum each selected pair over all eight colours,
preserving spin and chirality. Positivity gives
domination at fixed history. There are at most
eight distinct complete lines per chirality per
site on that list. The resulting products are
singlets. Insert **all** pairs from a given
block in this factor as one even square-zero
mark at its level. It can have any of the three
even residues. Its scalar is allowed at every
step.

For a doubled list with $k'$ raw slots from
one such mark the first-step bound is
\[
           p_{s-1} e^{C_0 n}(h_s/(4D_0))^{k'} .                   \tag{4}
\]
Indeed the raw list at this step is a single
ordered list across all new marks. Repetitions
vanish before bounding. A send specifies the
coordinate and one of three lists. At the
receiving weight $\sqrt{b_L}/h_s$ the sum of
open, send and accept costs relative to $h_s$
is at most $C_j L_s^{-3/2}+2\sqrt{b_L}/h_s$
by changes §3 and orderstep §1. The factor
$8^{k'/2}$ fits in a pre-ratio factor per
slot. A path length sum $l'$ adds cost at
most $C_j(1+n/L_s+k'+l'/b_{s-1})$ in projected
cover. Pay those four terms respectively by
the scale polynomial, $e^n$, the per-slot
factor and the spare length rate. The second
moment and six derivatives of the common
Gaussian marginal on the union of all reads
cost a polynomial in the cover, degree and
scale parameters by orderstep §2 at real
coupling. Absorb it by another cover exponent,
a fixed per-slot factor and an increase of
$p_{s-1}$. At most six slots lose their sharp
estimates. Take $L_s$ large after these constants
for (4). Concurrent marks use a product of
(4) by rooting the two tree sums at a
distinguished input and using the others'
total sums for hits. All older increments
satisfy §1. There is no cost for a cover
joining different blocks as part of the input.

Assign radius $y^{-C}$ divided by (4) to
each new block in this factor. The fixed
power $C$ can be taken large enough for §1
on all new inputs. The remaining individual
coordinates use a fixed number of such radii
at $N$. Apply (2), with the complete-line
functional of variation §1 at $t$, and undo
the radii. The two doubled degrees for a
given block sum to $2k$ and the number of
terms after the square root is at most $2^k$
there. This proves (3). In particular it
does not rely on the charge of an odd number
of pairs being nonzero.

## 3. Projected actions and assigned adjoints

Use the same estimate for words of projected
generators $E_P$ in startup (1) with $D_0$
replaced by two. Include $j'$ prescribed
microscopic adjoints to the far left of the
fine letters, with the additional factor
$C_\epsilon M^{(-5/2+\epsilon)j'}$. Use a
bounded number of these adjoints. Require
the projected centers of a finer group to
miss the coarser actions by a polynomial
distance $D$ in coarser units, including
the assigned microscopic letters. At equal
levels no margin is needed.

For this assertion use numerical path
majorants in bands §§1,3 for $P,1-P$.
For clarity the free unit-vector symbol
and its complement have bounded exponential
Fourier sums by orders §1. Transport each
path and compare products by exchanging
edges, at cost $C(1+l')^2$ times the cap.
Choose the cap small enough for the square
error in this numerical sum at a smaller
rate to be below $1/2$. The binomial
correction of bands then has a geometric
sum. Taking a supremum of the scalar bounds
on the individual paths before the link
integration thus costs a pre-ratio constant
per letter. The displacement $l'$ adds
$C(1+l'/b_s)$ balls. Choose $D_0$ also
above the corresponding fixed powers of
these constants and take $h_s\ge4D_0$.

Expand in $X,X^\dagger$. At coincident
coordinates the CAR give $XYX=X,YXY=Y$
for opposite letters, and equal successive
ones vanish. The final move of adjoints
to the left costs at most two terms per
coordinate. Keep each surviving subword's
original cover enlarged by the displacements.
A deleted pair saves both slot factors.
Across levels the short terms have no
contraction with a finer adjoint since
the composed box displacement in parent
units is bounded by $C J_N$ and the
assumed margins hold. Move each remaining
adjoint through the output word to the
bra. This gives exterior multiplication by
the corresponding column of retained (3),
costing the displayed power on assigned
fine adjoints and at most one on the others.
All per-slot costs fit by the above choice
of $D_0$. For polynomial total degree
$\le C y^B$ cut displacements at $y^{B'}$,
$B'>B+4$, before choosing $D$ sufficiently
large. Longer displacements cost
$\exp(-c y^{B'}/b_N)$ by delay. Even
all cross contractions have at most
$\exp(C y^B\log(2+y))$ choices and lose
at most a fixed power of $M$ on assigned
adjoints. Use (3) on the remaining list.
The loss of all inspections is at most
$\exp(C y S_y^{3/2})$. Thus this tail also
fits the result. Bounded Borel window
multipliers with pointwise sum of outcome
moduli at most one can be suppressed after
this return to the individual histories.
