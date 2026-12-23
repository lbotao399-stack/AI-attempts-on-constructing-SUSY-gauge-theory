# The full sequence for translated gauge cylinders and ordered equation contacts

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap D02–D04 and E10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December UTC.
Use [the expanding original thermal sequence and source convention](overlap_valence_physical_dec23.md),
[the line estimate (3)](overlap_valence_lines_dec23.md) and
the [gauge cylinders on four-space](four_space_balanced_equations.md),
blob **2360875ccd895312c3a81387a997aa24de145a33**.

## 1. Prescribed disjoint segments

Let $W$ be a list of $s$ axis-parallel straight products of
positive fine links, each along a simple interval of length
at least $L+2$ with $L=\lceil\beta\ell^2\rceil$.
Their fine edges must be disjoint. Endpoints, crossing vertices
and parallel lines are otherwise unrestricted. With $dg$ product
probability Haar and $d=\beta^{-1/16}\ell^{20}$,
$$
       \boxed{\displaystyle
       \sup_{\|F\|_\infty\le1}
       \left|\mathbb E_0 F(W)-\int F\,dg\right|
                                   \le C s^{3/2} d .}                \tag{1}
$$
This applies to the prescribed positions, with no random origin.

Indeed assume $s^{3/2}d<1$, else use two. Order the Haar
integrations and center the current difference in the
designated segment. Pick a window of $L$ interior slices.
Forbid all nonzero transverse differences of the designated
line from the other parallel lines, with both signs. As in
lines §4 at least $A/(2s)$ transverse translations remain
in a packing. A parallel product on the **same** line in
the original list avoids the window by edge disjointness.
The forbidden differences keep every product of every other
copy off the chosen free bonds, except for its own designated
segment. Orthogonal products never use an axial bond.
Use lines (3) with empty matrix list and translation invariance.
Each difference costs $C\sqrt s\,d$, proving (1).

For a finite collection of fixed physical paths on the
prescribed ternary grids, subdivide the union of collinear
intervals at their endpoints. Use each resulting elementary
interval exactly once as a group argument, and read a reverse
occurrence by its inverse. The positive lengths are fixed
in physical units, so (1) applies eventually. Further
subdivision gives the same prescription since a product
of independent probability Haar variables is Haar and
distinct former segments have disjoint descendants.
This includes repeated edges, traversals of closed polygons
and products based at one specified vertex.

## 2. Several moving base points

For each label $\nu$ let $F_\nu$ be a bounded Borel function
of a fixed finite list of these paths, for example a function
of the normalized traces of several Wilson loops based together.
Translate the entire list by a fine site $z_\nu$.
Write $I_\nu$ for the Haar integral of $F_\nu$ using the
single subdivision for that list. Different lists are summed
at independent positions, each with physical weight $a^4$.
All tests have support in a fixed compact box.
Normalize the functions to have supremum at most one.

The fraction in physical counting volume of position tuples
at which two different lists have a pair of parallel segments
on the same line is at most $C a^3$. In fact after fixing
one of the bases, collinearity prescribes three coordinates
of another base, with at most a bounded number of lifts.
Only finitely many segment pairs occur. The bounded physical
boxes and path shapes fit in the expanding torus. On the
complement the union of the individual subdivisions already
has disjoint fine links. Thus for any smooth joint position
test $\Phi$ of the $r$ bases,
$$
 \begin{aligned}
 &\left|a^{4r}\!
 \sum_{\substack{z_1,\ldots,z_r\\\mathrm{fine\ sites}}}
 \Phi(az_1,\ldots,az_r)\,
     \mathbb E_0\prod_{\nu=1}^r F_\nu(W_{z_\nu})
      -\left(\prod_{\nu=1}^r I_\nu\right)
               \int_{(\mathbb R^4)^r}\Phi\right|\\
 &\hspace{35mm}\le C\big[(d+a^3)\|\Phi\|_\infty
                                      +a\|\Phi\|_{C^1}\big] .         \tag{2}
 \end{aligned}
$$
Use the trivial bound two on the excluded tuples and ordinary
cell quadrature. The integral is with Lebesgue measure.
In particular the variance of a single smeared cylinder tends
to zero by applying (2) to it and its conjugate. On a prescribed
coincidence use the joint list there before taking its Haar
integral. For a simple closed loop its fundamental trace divided
by two has mean zero and second moment $1/4$, since the tensor
square of the fundamental contains the trivial representation
once. Two independently smeared copies have limiting second
moment zero. This distinction is retained by (2).

## 3. Ordered gauge equations

For each elementary segment use the lift $L_e(v)$ of
[ordered edge equations (1)–(8)](ordered_physical_edge_equations.md)
with its actual length replacing the common block width.
Here $v$ is in the Lie algebra at the segment origin.
Each fine derivative uses the inverse adjoint of its preceding
prefix divided by the number of fine links. The prefix is
independent of the differentiated link. Thus each lift has
zero Haar divergence and acts on the segment as the generator
$X_e(v)$ of left multiplication. On a concatenation, its
coarser lift is the sum over pieces with length fractions
and the corresponding transported directions. This follows
by grouping the prefix sum according to the containing
piece. It works also when the piece lengths differ.
Upon iteration all derivatives of inner prefixes remain.

For a fixed ordered list of $j$ such lifts $L_1,\ldots,L_j$
let $X_1,\ldots,X_j$ be their induced operators on the
subdivided arguments. For the **full** tagged gauge density
$h$ relative to product Haar $dU$, including all gauge terms,
equation corrections, marked rows and the single Majorana,
the exact reading is
$$
 \frac1{Z_0}\int (L_1\cdots L_j h)\, F(W)\,dU
       =\frac{(-1)^j}{Z_0}\int h\, (X_j\cdots X_1 F)(W)\,dU .        \tag{3}
$$
Use smooth $F$ here. The marked factors are smooth on the
admitted neighborhood at every cutoff because their masses
are strictly positive. The Wilson gap and smooth gauge
weight give the same zero extension as for the original
density. Alternatively (3) defines the transposed derivatives.
The identity includes the differentiated minors even when
a bare vacuum factor vanishes. It controls a specific sum
of contacts. It need not bound the term obtained by
differentiating only the untagged vacuum.

At the fine widths of physical §3 take smooth joint tests
of the $k$ equations and $l$ gluino tags there. For fixed
disjoint segments, first apply physical (2)–(3) with the
spectator on the right of (3). For $k=l$ take the limiting
signed determinant of the mixed contacts. For all other
allowed nonempty lists the limit is zero. Multiply the
result for the fermions by
$$
                       (-1)^j\int X_j\cdots X_1 F\,dg .             \tag{4}
$$
A bare total derivative with constant contact tensor has
zero Haar integral for $j\ge1$, by zero divergence. A
smooth coefficient $B(W)$ included inside $h$ instead
multiplies the integrand in (4). For example with
$B=F$ the normalized fundamental trace of a simple loop
and one segment traversed once, the sum over the three
original generators of the second derivatives on that
segment gives
$$
                 \int B\Delta_e F\,dg
                         =-\tfrac34\int F^2\,dg=-\tfrac3{16}.
$$
Here $\Delta_e$ uses the three original $-{\rm i}\sigma_i/2$
directions. This is a derivative contact with the multiplier.

The same assertions hold in (2) with independently smeared
bases and prescribed derivative lists within each cylinder.
On exceptional tuples with shared links use the original
lifts on the full product. Each normalized lift on a link
word costs at most a constant times the number of its
occurrences in the fixed path list times the direction norm.
Indeed the coefficients in one prefix sum have total
absolute length weight one. Differentiation of any inner
prefix has this same bound, since it is itself a partial
word, with inverse factors differentiated by the product
rule. Induction at fixed derivative order gives a bound
by $C_j$ times the supremum of derivatives through order
$j$ on the fixed product arguments, even if a shared
segment is short. Thus the exceptional tuples still cost
$C_j a^3$ after physical (3). For a joint spacetime test
take the Fourier expansion in the fermionic variables as
in physical §5 uniformly in the gauge base points and
apply (2) to the mixed diagonals. A $C^{4(k+l)+3}$ test
seminorm on the common support suffices, allowing one
additional derivative for quadrature. For the odd separated
groups at long widths the entire estimate follows from
physical (4) with the same bounded transposed spectators.

This gives full-sequence distributional readings of the
specified physical tags and cylinders in place of a compactness
choice for the gauge variables. It does not identify a
renormalized local curvature from the Haar paths, establish
four unmodified ordinary rows, or resolve the full interacting
Schwinger–Dyson identities.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
