# What is kept on a shared path?

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E10.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6929abb4da4672ed88fa1f91d3b05a13fc100805).

## 1. A through interval at a gauge equation

Suppose that, on fixing an elementary
assignment, the measured dependence on
one line is through a product $g$ on
an actual stretch of length $2D_*$
or more, with all other measured bonds
outside its interior. This includes
dependence of the form
$$
               F(lgr,\;sg^{-1}t,\;gqg,\;\text{other data})
$$
with bounded Borel $F$. All five outside
factors are outside that stretch. The
same stretch can occur in a path and
in the external graph. Place the
distinguished gauge stencil strictly
inside the stretch, with both of its
varied bonds there or off the measured
bonds. The unpaired and physical gaps
of Setting still apply.

In [Compression (2)](compression.md)
one integrates $g$ just once. Every
contact containing this motion can
be omitted to arbitrary power if it
misses any remaining short edges, even
with the other equations present. No
derivative of $F$ appears in this
bound. In particular an interior path
does not by itself require that motion.
With an independently fresh matrix
in every occurrence the conclusion
would use a wrong leading term. For
example $\operatorname{tr}(g g^{-1})=2$
at every argument, whereas the
integral of $\operatorname{tr}(g h^{-1})$
is zero for independent fundamental
Haar variables by $g\mapsto-g$.

For an actual list for which this kind
of omission is automatic take only
the fixed straight measured grid with
its true subdivisions, turns at grid
vertices, arbitrary common functions
of its products and any separated
microscopic equations. Each nonempty
subinterval is eventually long. The
entire reduced graph is empty. For an
example retaining both elementary
fermion types and all their columns
use [Trees (2)](trees.md) instead.
On all nested widths the same result
about needing **no new measured path
rule** holds on the whole retained
output. That proof also treats the
assignments with short terminal
segments, by the unpaired-site gaps.

## 2. A short segment need not be observable

Take products $g x$ and $x^{-1}h$
with $g,h$ long, disjoint as bonds,
and the single short segment $x$
between them. Allow arbitrary functions
of both products and of the through
product $g h$. Integrating $g,h$ gives
a result independent of $x$, since
$g'=g x$ and $h'=x^{-1}h$ are again
independent Haar and $gh=g'h'$.
This is a free vertex of Compression
§3. The conclusion is unchanged
if both named products are read
backwards or their matrix entries
are contracted in another order.
It need not hold if one also exposes
$g$ itself. That gives access to
$g^{-1}(g x)=x$, and the relevant
short endpoint is then protected.

More generally a bridge between two
fixed endpoints can transmit an
observable even when its interior
vertices are all free. For example
$x y$ on a two-edge chain is unchanged
under $(x,y)\mapsto(x a^{-1},a y)$.
It is arbitrary as a function of either
edge with the other held fixed. This
is why the deletion is a leaf deletion,
not deletion of every edge that
belongs to no loop.

## 3. A short loop can matter

The fundamental test $\operatorname{tr}
(U_1 U_2 U_3^{-1}U_4^{-1})/2$ on one
plaquette is gauge invariant at every
vertex. None of its edges can be
deleted by that fact. For example,
when the other links are the identity
and $U_1=\operatorname{diag}(e^{i t},e^{-i t})$,
the value is $\cos t$. A link derivative
in this torus direction is $-\sin t$.
This checks only dependence of the test.
It does not on its own prove a divergent
contact of an integrated gauge equation.

For the latter issue see the independent
construction in
[Measured equations, plaquette (15)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7fe55d2e1324e17905d4c6e7c1be1b0474fbeefe/n1/research/overlap_adjoint_20261205/MeasuredEquations/plaquette.md).
It gives, under its hypotheses, a sequence
tending to zero in the null coordinates
with divergent measured value on an
unmodified short reading at fixed period.
There is no unpaired column to cut.
In the first prescription here, for
one surviving literal gauge component
with no physical spectator, Contacts
(2) cancels that measured hit exactly.
In the second, [Small (2)](small.md)
keeps the small measured mean and
cuts the centered fluctuation at its
incidence. The two instructions make
different finite changes.

## 4. Why the measured rules do not assert decoupling of the history

If $Y$ is an extra observable of the
conditional integration, its pullback
at fixed original links need not be
locally constant at an equation site.
Even when $Y$ does not contain an
elementary variable, applying a gauge
identity can act on that pullback.
This is why [Limit §3](limit.md)
uses the scalar physical evaluation in
its restoration of a one-point number.
[Output §2](output.md) instead compares
with the **full physical column** before
testing the output. A future use of (1)
there with a history test acting through
the site must keep that column. Omitting
it as a separated centered null would
require an additional statement about
that test.
