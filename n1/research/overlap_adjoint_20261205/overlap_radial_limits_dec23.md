# Physical overlap histories with no preferred coordinate directions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14, D01, D04, D06 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the common mass and physical paths](overlap_radial_target_dec23.md)
and [the band estimate](overlap_radial_spectrum_dec23.md)
at **d7a582307051cf09767ed7568dada500aa306bdf**.
Here $q$ is the number of distinct nonempty elementary
segments in the fixed polygonal graph, $W$ their fundamental
products in the given orientations, and $dW$ product
probability Haar. The original probability is on all links.
Every fixed compact geometry with the margins in spectrum §1
is allowed.

## 1. A fixed graph with a growing number of axial runs

We claim
$$
 \sup_{|F|\le1}\left|\mathbb E_m F(W)-\int F\,dW\right|
                   \le C q^{3/2}\beta^{-1/16}\ell^{20}.              \tag{1}
$$
This is for all sufficiently fine lattices at fixed geometry.
Apply [slabs (1)](overlap_thermal_boxes_slabs_dec23.md) to
the **conditional entropy** in the axial direction of one
isolated run from [geometry §1](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md).
The other parts of the graph may share bonds. In the chosen
window of $L=\lceil\beta\ell^2\rceil$ consecutive slices
inside the run, each other elementary segment uses axial
bonds on at most four lines. Indeed its tick path meets
the window on at most two axial runs since each nonzero
axial step of a fixed line has length at least a fixed
positive multiple of $\eta/a$ for small $a$. The two
connector paths each have only one run on that axis.
The same count holds for this segment itself. Its designated
axial bonds are used just once in the whole graph.

For detail, free the internal axial bonds at one parity
of transverse lines, conditioning on the rest. Under the
pure gauge conditional the lines are independent. Center
in the chosen whole segment at fixed values of the other
arguments. Average simultaneous transverse translates with
the designated line in the free parity. The expectation
is unchanged by the original translation symmetry, including
the determinant-one sign change restoring the spin seam.
At most $4q$ lines are needed. Each free line is used in
at most a fraction $8q/N^3$ of these translates. The sum
of conditional entropy increments of all lines is bounded
in expectation by $C N^3\beta^{-1/8}\ell^{40}$ by slabs (1)
and the chain rule. The entropy of a sublist to the pure
product is at most the sum of its increments in the full
ordering by convexity upon averaging out preceding unused
lines. The average replacement error is consequently at
most $C\sqrt q\,\beta^{-1/16}\ell^{20}$ by the entropy
bound for variation distance and Cauchy–Schwarz.

The designated internal product contains at least $L/4$
good bonds except at cost $C/\beta$, as in [the gauge
argument §2](overlap_thermal_rows_gauge_dec23.md),
blob **2decb415dbfb49fcade8038dcfcde7b4dcac35b5**.
For the inverse sense use the adjoint matrices and inversion
of probability Haar. Replacing this product by Haar costs
an additional $C/\beta+C\beta^{3/4}e^{-c(L/4-1)/\beta}$.
Independence and Haar invariance then give zero for the
centered term. Telescope over the $q$ arguments to get (1).
Counting every tick on the path in the entropy estimate
would not give (1).

## 2. Mixed terms

For equation tag $i$ and ordinary tag $j'$ with anchors
$Y_i,Y_{j'}$ define the continuum source entry
$$
       M^*_{ij'}=\mathbf1_{\{Y_i=Y_{j'}\}}
                        \int f_i(X)^T C^{-1} f_{j'}(X)\,d^4X .
$$
Color is paired by its original identity in the common frame.
Uniformly on the unit test balls at fixed anchors,
$$
 \boxed{\displaystyle
    \mathbb E_m |v_i^T C^{-1}v_{j'}-M^*_{ij'}|^2
                 \le C(\eta+\beta^{-1/16}\ell^{20}).}               \tag{2}
$$
For equal anchors the transported matrices cancel pointwise,
and the quadrature error is at most $C a$ in modulus.
For unequal anchors the second moment is a double sum on
positions $X,X'$ with volume weight $a^8$. Discard the
coordinate strips of width $\eta$ at the two relevant
anchors for each position. Their volume cost is at most
$C\eta$. In each remaining step all four runs have lengths
exceeding $L+2$ eventually, since their displacement
component divided by $aM$ is at least $\eta^2/a$.
Thus in a given axial window each of the four paths uses
at most two lines. This count includes any partial first
or last steps in the window.

Hold $X'$ fixed. Outside volume $C\eta^3$ in $X$, the first
path has an interval of at least $c\eta^2/a$ bonds unused
by the three other paths, by geometry (2). This also treats
coincidences of the two positions. Apply the replacement
of §1 to the single adjoint occurrence there. It has zero
Haar mean. The remaining matrices, including the conjugated
second product, have bounded norm and the window sees at
most eight axial lines. The modulus after expectation is
at most $C\beta^{-1/16}\ell^{20}$. Sum the two bounded
physical volumes. This proves (2) without a gauge test
inside the second moment. Cauchy–Schwarz then permits any
bounded full-link multiplier in the **first** moment
error. The constants in (2) can grow when two distinct
anchors approach each other.

## 3. The resulting four-space functional

Use the ordered source exponential with only the entries $M^*_{ij'}$ from §2.
Push the actual normalized source coefficients onto $W$.
The sum of the variation masses of their errors from this
exponential times $dW$, weighted by the exterior radii
with total at most $R$, is at most
$$
      C_R\left[\beta^{-1/50}
       +(\eta+\beta^{-1/16}\ell^{20})^{1/2}
                       +q^{3/2}\beta^{-1/16}\ell^{20}\right].       \tag{3}
$$
Use spectrum (3) on the whole surplus and telescope the
two mixed exponentials using (2) on one entry at a time.
The exponent norms are at most $C R^2$, and the sum of
the marked pair weights is at most $R^2$. This argument
uses deterministic labels, with no supremum over adaptive
tests in (2). Use (1) only on the deterministic comparison
coefficients. Countable summable lists follow by exhaustion.
The estimate includes the absolute band sum of spectrum §2
on the ordinary part.

Hence for $k$ equations followed by $l$ ordinary fields
the limit in **field order** vanishes for $k\ne l$ and is
$$
       (-1)^{k(k-1)/2}\det[-M^*_{i,k+j}]_{1\le i,j\le k}\,dW
                       \qquad(k=l).                                 \tag{4}
$$
The first sign orders the mixed Pfaffian. The minus inside
comes from changing source to field order at degree $2k$.
The empty determinant is one. Choose a common anchor and
the two spin components with nonzero charge pairing against
the same real bump and color. Its one mixed field pair has
the nonzero limit minus the charge pairing times the integral
of the squared bump. At arbitrary degree a smooth joint test
is evaluated on each paired diagonal with the displayed
signs, equality conditions and spin contractions, including
intersections of the diagonals. The bound for this assertion
is (3) multiplied by $C_n\|\Phi\|_{C^{6n+2}}$ for $n=k+l$.
Expand after compact cutoff on a larger box as in [series §3](overlap_thermal_rows_series_dec23.md).
A frequency shell at radius $d$ costs at most
$C_n(1+d)^{4n-1+n-6n-2}$ after restoring the one-row norms.
These powers sum absolutely for $n\ge1$.

Normalization, multilinearity, odd permutation signs and
restriction to any smaller list pass by the explicit formula.
The same path is used on a repeated segment and the inverse
on a reversal. Further subdivisions compose by Haar convolution,
including a common refinement for any two fixed graphs.
All limits use the same sequence without extraction for
individual words. Fixed-geometry dense smooth position tests
extend by the displayed seminorms. The constants are independent
of $i$ once the box fits. Thus (4) holds on every joint
sequence with $i-j\to\infty$, and with $i-j$ fixed sufficiently
large first, followed by increasing that difference.

One may take the volume limit first in any of [the fixed-cutoff
states §§1–4](overlap_thermal_boxes_state_dec23.md),
blob **4d3a39923d06b5863070928c624cde65b970f997**.
Indeed each chosen path and test has finite support at fixed
cutoff. The local variation convergence and the fixed-$m$
approximation to the inverse there apply to each entry of
the unmarked polynomial, with the original equation correction.
Absolute summability at that cutoff follows from the deterministic
bound on the conditional norm by $\exp(C_R(1+a/m))$.
The unmarked estimate (3) passes with its constants unchanged.
Then let $j$ increase. This includes $m=a\beta^{-1/10}$.
Continuity of individual discontinuous spectral projectors
under the first volume limit is not needed or claimed.

## 4. Rotation and translation

A simultaneous rigid displacement carries the entire graph,
all positions, profiles and anchors, including their equalities.
It preserves incidence on each line, up to choices of orientation
that preserve Haar. For a proper rotation the spin matrix $S$
satisfies $S C^{-1}S^T=C^{-1}$. In fact the [original charge
relations](measure_and_chiral.md) give
$\gamma_\nu^T C=-C\gamma_\nu$. Every distinct plane generator
$\gamma_\mu\gamma_\nu$ has transpose times $C$ equal to minus
$C$ times itself. Exponentiate and compose. The pair
diagonals and their Euclidean volume forms are invariant.
Equations (3)–(4) thus give covariance under translations
and proper rotations in the limiting position distributions with
their original spinors and transported external labels.
No angular tuning or direction-dependent factors enter (4).

This does not imply continuity in the probability norm of
one moved unsmeared graph entry. A fundamental trace around
a simple nondegenerate polygon has mean zero and second
moment one. Its moment against an independently translated
copy is zero for arbitrary small generic displacements, by
Haar independence on distinct intervals. With independent
smooth compact smearings of rigid placements use integration
of the limiting words. Passage from the finite-cutoff
integrals for bounded continuous graph tests follows by
dominated convergence. The mixed entries are bounded
uniformly without any replacement, the surplus by spectrum
(3), and the norm of the original gauge marginal is one.
All are Borel functions of the placements by the rounding
rules and finite evaluations. Thus no lower bound on anchor
separations is required under the placement integrals.
Unrestricted physical operators and their anisotropy
and mixing remain separate questions.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
