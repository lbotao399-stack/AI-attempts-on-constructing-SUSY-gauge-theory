# Before integration on a regular patch. Link coefficients, tree changes and the two occupied ends

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We work in the original massless theory
with four antiperiodic spin signs, trivial center background and the
[variable order history](../overlap_adjoint_20261205/overlap_schedule_bands_dec26.md).
Use [the fixed source, pp. 115, 119, 144, 171–179](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf)
for the prescription. This note gives the primitive coefficient input of
[the one-tree estimate](../mass_gap_u1_post_map140_actual_sources_20261229/notes/U13-original-14-10-14-12-complete-one-tag-tensor-window-source-dec30.md)
and [the mixed calculation](../mass_gap_u1_post_map140_actual_sources_20261229/notes/U13-original-mixed-stationary-first-two-cumulants-and-tag-covariance-dec30.md).
It also gives a bound for connected responses to the independent
tree choices, including when full inverses extend across the torus.

Fix the two neighboring types and the absorbed neighboring ratios
in [Stationary history §1](../overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md).
Constants may depend on these. They are independent of the torus,
finer depth, window size $r$ past onset, and the tree at each site.
Use unscaled logarithms $X=(a,B)$ at the identity, coarse links
$e^B$ and fine links $e^a\overline V(e^B)$. The fine variables
are embedded by zero on the internal tree. All numerical
choices are those on the regular branch with no holes. Omit
indicators and outer profiles only in forming germs, exactly as
in [Generated §§2–3](../overlap_adjoint_20261205/overlap_occupied_generated_dec24.md).
Keep the flat subtraction, complete path labels, open slots,
and the physical coordinates of every retained root. At a
fixed occupied root take the fine preimages in its own cell.
At rough inputs these analytic formulas need not represent
the integrand.

## 1. Estimate

Write $T(I;\theta)$ for a coefficient with named positions $I$,
including its root if present, and the whole set $\theta$ of
internal tree choices. For example an open matrix has both
endpoints in $I$. For each multi-index $\alpha$ of actual
logarithm variables let $T_\alpha$ be the ordinary power
series coefficient, with factorials already divided out.
Put $S=S(I,\alpha)$ equal to the union of the sites of $I$
and of the variables with positive exponent, using projected
initial endpoints in output units. Let $\ell(S)$ be the
minimum length of a connected lattice tree containing $S$.
Use
\[
 p_\alpha(I)=\sup_\theta |T_\alpha(I;\theta)|,\qquad
 q_{\alpha,v}(I)=\sup_{\theta,\theta':\,\theta=\theta'\ {\rm off}\ v}
                |T_\alpha(I;\theta)-T_\alpha(I;\theta')| .
\]
For positive $c,\rho$ use the two bounds
\[
 \begin{split}
 \sup_x\sum_{I,\alpha:\ x\in S}
                \rho^{|\alpha|} e^{c\ell(S)} p_\alpha(I)&\le A,\\
 \sup_x\sum_{I,\alpha,v:\ x\in S\cup\{v\}}
                \rho^{|\alpha|} e^{c\ell(S\cup\{v\})} q_{\alpha,v}(I)
                   &\le A .                                      \tag{1}
 \end{split}
\]
For a scalar keep a site root until after the estimate.
In particular the supremum over all backgrounds of tree
choices is **inside** the sum. A change is measured even
when its site is the only fixed index. A bound on a response
with only smooth low momentum arguments would not imply (1).

For the following raw families there are common $c,\rho>0$
and $A=C(1+\Upsilon)^C$, where $\Upsilon$ bounds the
incoming unscaled loop array.

* The affine rows, Gram, source, covariance, mean,
  paired logarithm and residual square, in their ideal
  and actual localized versions. The comparison for each
  localized minus ideal quantity has the extra factor
  $e^{-c' r}$ for some $c'>0$.
* The six energy rows, the fine and coarse classical
  corrections, loop and Haar rows, and the affine
  subtractions. At field degree two the **classical**
  rows after their respective affine subtractions have
  the extra factor, separately at each row.
* The occupied expression $W$ of
  [Mixed (1)](../overlap_adjoint_20261205/overlap_occupied_mixed_dec24.md),
  with its scalar at the specified root, graph at the
  first open endpoint, and the two rectangular ends
  and internal pairing before taking moments.
  Cutting its convergent path expansions at length
  proportional to $r$ costs the same extra factor
  in the difference. Include the direct transports
  used for zero-field subtractions in this length.

The assertion about infinite Taylor series uses **raw**
analytic extensions of the regular germs at zero. Only
a fixed number of derivatives is used after axial
adjustment. No analytic assertion is made for a radial
cutoff at its transition. For any fixed order the
individual ordered Taylor tensors, the bounds (14.10)
and the unscaled derivative bounds on a smaller
polydisk follow by polarization or direct differentiation,
paying fixed factorials and a reduction of $\rho$.
For example at order $h$ the sum of all the derivative
multiplicities of a monomial of degree $m$ is at most
$m^h$. A derivative site still counts as a hit.

## 2. Building the estimates with all spatial arguments

We detail a useful stronger way to prove (1).
For a map with prescribed row keep the absolute majorant
of every term at that row, summing all other indices,
the Taylor coefficients weighted by $\rho^{|\alpha|}$
and the tree differences summed also over $v$. Weight
by $e^{a\ell(S)}$ or $e^{a\ell(S\cup\{v\})}$
respectively. Use the column version also for matrices.
The maximum of the two ordinary bounds plus the maximum
of the two difference bounds is submultiplicative.
Indeed the two trees intersect at the shared index,
a monomial product uses the union of its sites, and
one difference is bounded by the sum of two products
by telescoping. A site variable at a shared endpoint
is summed only once. For the column bound perform the
sums in reverse order. Holding a row fixed suffices to
attach a vector or rooted scalar to another retained
position. Extra equalities, including a trace at a
named site, can be kept in the same majorants.

For (1) fix an arbitrary hit $x$. The distance from
the row to $x$ is bounded by the contributing tree
length. With $0<c<a$ use the extra factor
$e^{-(a-c)d(x,{\rm row})}$ to sum the row including
all its types, also when $x=v$. Thus this argument
loses rate only once at the end of a series. It works
for arbitrary finite periods since there are at most
$C(1+k)^4$ row positions at distance at most $k$.

On a fixed patch the analytic primitives are supplied by
[Frames](quaternion-frame.md) and
[the stationary slice](stationary-input.md).
The copy, the rooted frame, relative transport, bond,
its derivative, group logarithm, and Haar log in a fixed
chart have finite absolute series on a smaller polydisk
by the finite-dimensional Cauchy bound. All offsets
and the number of variables in such a patch are bounded
at fixed type. The constant term of a group transport
is the identity. In matrix operator norm its series
of absolute coefficient norms thus costs $1+C\rho$.
The same is true after inserting tree masks, with
variation in the constant term handled separately
for projections. The active projection $P_\theta$
is diagonal, and a nonzero difference of one diagonal
entry is supported on its own cell. A tree path in a
cell reads just that cell's choice. The minimizing
predictor on this branch has no fallback choice.

For each transported term of total native length $d$
the majorant for the variable transports is at most
$(1+C\rho)^{C(1+d)}$. A telescoped tree change costs
at most a further $C(1+d)$ summed over its possible
positions. The complete tree length including any
such position is at most $C(1+d)$. For a sum of
paths the deterministic absolute weights have an
exponential moment, so choose first $a$ and then
$\rho$ small enough to retain a positive spare
exponent in $d$. In particular the loss on discarding
$d\ge c_0 r$ is exponentially small. The same
reasoning applies to products of paths rooted at one
site, using their total length. A fixed number of
prior differentiations, as in an affine derivative
row, costs a length polynomial on the smaller disk.
These arguments charge every lift before projection
onto torus links, including paths that return to
the same link. An opposite spin sign costs one in
absolute value. No assumption of a unique lift from
the two endpoints was made.

## 3. The six physical rows before summing roots

Use [Completion §§1–4](gauge-completion.md) for the
two metrics, $M,N$ and their path exponents,
[Schedule comparison](schedule-comparison.md) for
the variable orders, and [Stationary input §§3–4](stationary-input.md)
for the transported classical and loop arrays.
Their absolute path estimates are exactly of the type
in §2. They include the two factors of any row square
and their common anchor. At a displacement of a
plaquette use both the displaced term and the direct
term. The same hit proof works with a bounded shift
of the anchor. In particular for each of
$\ell,\ell',M,N$, cutting at the prescribed length
$\lfloor r/10^5\rfloor$ in fine units **before**
multiplying costs $Ce^{-c' r}$ in the row and column
estimates. Products are compared by telescoping.
The good branches of the direct terms use the squared
fundamental chord, analytic in the logarithms.

Write $u=a+T_{\rm cp}B$ for the linear fine argument.
At zero field let
\[
 e_1=\mathcal J d u,\qquad
 Y_1=\sqrt\kappa (B-Q_r u),\qquad
 e'_1=\mathcal J'd'B,\qquad (v_1,z_1)=M e'_1 .
\]
Here subscript 1 denotes homogeneous degree, not
the transported component. The uncut first derivative
of $v'$ equals $e'_1$. The chord squared and the
squared Lie coordinate have identical quadratic
parts in the prescribed metric. Transport changes
multiply a vanishing curvature. The following is
the quadratic calculation at each individual row
in (10.9), using the grouping of its channels.

1. At a fine plaquette the quadratic part is
   $\tfrac12 |e_1-v_1|^2$. These are exactly the
   two fine components of the linearized affine
   square of (10.15). In particular the derivative
   of the copied field is included.
2. At a bond the answer is $\tfrac12 |Y_1-z_1|^2$,
   the corresponding noise square.
3. At a coarse plaquette the two occurrences of
   $e'_1$ are identical and their coefficients give
   $1-\tfrac12-\tfrac12=0$.
4. At the mismatch row the linear bracket is
   $M^*(e_1,Y_1)^t-e'_1=0$ by Completion (5),
   evaluated at this output component for arbitrary
   $u,B$. The other factor vanishes to first order.
5. At the complement row $Ne'_1=0$ since
   $P'\mathcal J'=\mathcal J'$ and $d'_2 d'=0$.
6. At the defect row the middle matrix at flat is
   $1-M^*M-N^*N=0$ on the whole doubled space.

The identities in 4–6 are of complete rows, including
all their internal sums. At a fixed tree choice they
are identities in the physical inputs, and hence
also hold on substituting the active projection.
The two affine subtractions in 1 and 2 use all
potential stencils, including coefficients that are
zero at flat. On the no-hole geometry
every plaquette meets an active link since a tree
cannot contain its cycle. Every bond predictor has
a potential crossing edge, since its lifted path
joins distinct cells. These edges are active even
if a particular coefficient vanishes. Thus all
these rows enter the square completion.

Thus for each named row after subtraction its quadratic
part is the difference from a zero tensor on the same
torus. The tail estimate of §2, including changes of
the tree, applies to that difference. Every additional
classical correction begins in degree at least three
by its curvature factors. Loop and Haar terms are
unscaled and use the ordinary bound. This proves
the claimed quadratic estimate *before* any axial
gauge adjustment. Using an identity for the total
energy alone here would allow a divergence between
rows with different adjustment paths.


## 4. Inverses and a root-dependent window

Use the row and column algebra of §2. The completed
Gram and source are
\[
    G=P_\theta L^t L P_\theta+1-P_\theta,\qquad
    j=P_\theta L^t f
\]
for the actual affine map $La+f$. The transpose is
the continuation of the real transpose. On this
branch $\overline V$, the copied covariant difference,
predictor derivatives, orientations and transports
in $L,f$ are covered by §§2–3. There is no hard
velocity term in these germs. Denote by $G_0$ the
constant term. Use the gap of [Windows §§1–3](window-floor.md)
for full and cut rows, also on every principal set
$O$ with every color, with identity completion
before compression. For $u\ge0$ let $R_O$ be the
zero extension of $(G[O,O]+u)^{-1}$. At flat
\[
 \sup_{\theta,O}|R_O(0)_{ik}|
        \le C e^{-a_0 d(i,k)}/(1+u) .
\]
Here $0$ denotes the background. The estimate follows
from the flat spectral interval and exponential
matrix sums, so the supremum is entrywise. Its tree
version follows from the exact resolvent identity
\[
 \delta_v R_O(0)=-R_O(0;\theta')\,
                     \delta_v G_0\,R_O(0;\theta) .
\]
The set $O$ is held fixed. Each factor has a
simultaneous absolute majorant independent of $O$.
Summing over the site $v$ is allowed by §2. Thus
the two bounds there hold for the entrywise majorant
over $O$ at a smaller rate, the difference with
$(1+u)^{-2}$.

Now $\Delta=G-G_0$ costs $C\rho$ including the sum
over tag changes by shrinking the common radius.
Consequently the series
\[
       R_O=\sum_{m\ge0}(-R_O(0)\Delta)^m R_O(0)
\]
converges with ratio at most $1/2$ in the same
majorants, uniformly in $O$. Zero extension in
this formula implements every compression. The
positive orders cost $C\rho/(1+u)^2$. The difference
of the two full inverses for cut and uncut paths
costs $Ce^{-c' r}/(1+u)^2$ by inserting the Gram
difference between them. These arguments establish
a bound on the full coefficient array, with no
factor for the number of possible principal sets.

Let $T_u$ use the physical principal window of
radius $r/20$ at each column $i$ of the cut data.
For $E=(G+u)T_u-1$ the entries inside the respective
window are identically zero. Outside they are just
the product entries of $GT_u$ since $T_u$ vanishes
there. The connecting tree of every term has length
at least $r/25$ for large $r$. Reduce the rate to
gain $e^{-c' r}$. This works for both endpoint
sums of the array, even though the columns use
different principal sets. With $R$ the full cut
inverse we obtain
\[
       T_u-R=R E,\qquad
       \|T_u-R\|\le Ce^{-c' r}(1+u)^{-2}.                         \tag{2}
\]
The norm here includes the tree differences.
In particular a tag is never used to vary the
window center. The diagonal resolvent integral
for the log after subtraction at zero background
converges in the same absolute majorants by the
positive-order bound. Using (2) and the cut-path
comparison gives the error for the local paired
logarithm at each color trace. This pairing
subtracts the constant at the **same** tags.

The covariance and mean are $(T_0+T_0^t)/2$ and
$-T_0^t j$, respectively. By (2) their comparisons
follow with the same extra exponential. Substitute
the mean into each affine row before squaring.
The residual square again has the comparison at
that very root. By [Remote response §2](remote-response.md)
the uncut linear residual vanishes on every row
simultaneously, so the residual square starts in
degree four there. Its cut degrees two and three
are therefore exponentially small. These conclusions
use the original mean, not the symmetric covariance
applied to the source.

## 5. The occupied expression on the same branch

For this part retain a length in the series majorant in
addition to the positions in (1). This is the connected
length of [Curved transfer §§1–2](../overlap_adjoint_20261205/overlap_occupied_curvature_dec24.md)
with the root, displacement, argument and any direct
subtraction paths included. It pays for the trees used
above, up to a fixed multiplicative constant and bounded
shifts per factor. A fixed patch at one end may be
charged once per visit. In estimates for convergent
series first take the extra length weight sufficiently
small to preserve their strict geometric ratio.
The following details specify where absolute values
are taken in this procedure.

On the strict smooth branch the independent reference
and the compatible reference both equal the actual fine
field in the common frame. Indeed all upper bounds on
the fixed stencils hold strictly at the identity and
persist on a smaller neighborhood. Neither repair nor
the compatible clip modifies a link. The relative tree
gauge of [the corrected prescription §§1–2](../actual_C16_analytic_revalidation_20261231/C16-corrected-unmarked-analytic-clauses.md)
is then the identity as a germ, since both arguments of
the tree gauge are identical. In particular its derivative
on this branch is zero. This argument uses both fields
in the **same** variables. There is no estimate of a
changed region by differentiating this equality.
The auxiliary column is precisely the transported
convolution of Spin history §1. Its length and the
number of offsets are bounded at this step. It is
not a new definition of a measured letter.

At the bare width use the grouped power in
[Rotation §2](../overlap_adjoint_20261205/overlap_occupied_rotation_dec24.md).
For $T=1-H_{\rm W}^2/256$, group $T^k$ at each pair
of endpoints **before** forming absolute Taylor sums.
At flat each block is bounded by $\sqrt{12}(511/512)^k$
in Hilbert–Schmidt norm, with at most $(4k+1)^4$
endpoints for each starting point. For the fixed
large $k$ there the weighted bound is below $1/2$
with the complete read cost. Its constant is
independent of the trees. The positive-order
bound including tag differences is $O_k(\rho)$
by §2 for finitely many paths within this block.
Use a smaller radius so the sum is below $3/4$.
On this neighborhood the physical germ is the
untruncated power. The product with the remaining
$T^l$, $0\le l<k$, is summable in the sign series
since the scalar binomial coefficients have magnitude
at most one. The lengths may be assigned to the
whole blocks. On the admitted tori one may take
the side larger than the fixed block diameter,
then record the lifts also in the endpoint grouping.

At higher widths the transported free involution
has the exponential moments of Spin history §§2–3.
In its square minus the identity subtract the direct
transport of each convolution term on the cover.
The free convolution is the identity there and
spin signs multiply along the lifted paths. Each
difference has zero constant and costs $C\rho$ in
the series bound after summation by §2. Its sum
of tree differences has the same bound. Thus
the inverse square root series for the correction
converges at a fixed positive rate. This argument
uses the unmodified regular formula for the
involution. It requires no differentiability of a
smooth extension away from the caps. The stationary
displacement and retained scalar are curvature
arrays with the path weights of Stationary history
§§1–3. The displacement has zero constant and its
small-radius bound, including the tree differences,
is $C\rho$. Both the transport and the two
projections on the incoming graph are included.
In particular no separate derivative bound on
the graph is needed once its stationary array is
constructed.

Write $P,H$ now for the incoming and outgoing
occupied projections, $D=1+C_{\rm gr}$, and use
the two maps of [Rectangular §§1–3](../overlap_adjoint_20261205/overlap_occupied_determinant_dec24.md).
Form on the fixed full spaces
\[
 \Pi=P\oplus(1-H),\qquad R=(A_F D,A_G),\qquad
 Z=R\Pi R^\dagger,\qquad
 Z'=\Pi R^\dagger R\Pi+1-\Pi .
\]
Here a dagger on a germ uses adjoint Taylor
coefficients in real arguments and then their
analytic extension. In the wave variable the
two factors use the same continued multiplier.
The matrices have the majorants already proved.
For each free matrix $Z_0$ use its free resolvent
on a contour separating the positive spectrum
from zero and also at zero. Both free Gram gaps
and the strip for this choice are those of Spin
history §§3–4. Fourier coefficient decay follows
by shifting each cell momentum against its lifted
displacement on a smaller strip. Attach to the
result the sorted comparison transport $\mathcal V$
of Curved transfer §2 with the physical spin sign.
This yields a simultaneous absolute bound for
$B_z=\mathcal V((Z_0-z)^{-1})$.
Then
\[
       (Z-z)B_z=1+E_z,\qquad
       (Z-z)^{-1}=B_z\sum_{m\ge0}(-E_z)^m .                        \tag{3}
\]
For the error expand
$(Z-\mathcal V Z_0)B_z$ and the composition
difference of the two free transported symbols.
In the former telescope the finite undressed
product, grouping the direct path of each free
convolution, and retain all displacement terms.
Every path difference, corrected involution
error, graph term and wave difference has zero
constant at $(X,z_{\rm wave})=0$. For the bare
projection one may subtract the covariantized
flat coefficient of each grouped power before
summing. The sum of these direct terms is the
transported free projection by absolute convergence.
The charge for a direct path is at most a fixed
multiple of the complete current length plus a
fixed constant. Thus, after a rate reduction,
the bound for the error including its tag changes
is $C(\rho+|z_{\rm wave}|)$, uniformly along
the contour and at zero. This argument proves
the same estimate for $Z'$. Take smaller radii
so both errors have bound below $1/2$. These
are the path comparisons of the curved expansion,
so the geometric estimate in (3) retains the
individual lengths needed for cutting. It would
not follow from analyticity of a sum after
discarding its path labels.

Use the rows $K,T$ of $\Pi R^\dagger Z^{-1}$.
The graph, ordered internal pairings and ends use
\[
   -T A_G H,\qquad D K A_F,\quad 1-D K A_F,\qquad
   D K A_G H,\quad T A_F .
\]
All obey the claimed bounds. For the logarithm
retain the actual diagonal site in
$\tfrac12\operatorname{Tr}\log Z$. Integrate (3)
against the scalar log on the contour with the
sign for $(Z-z)^{-1}$. The bounded contour factor
preserves the length majorant. This is continuation
of the paired real formula and uses no inverse of
the physical vacuum coefficient. At a zero of
that coefficient the ordered transfer still
acts on every exterior degree.

For $W$ subtract each scalar flat term at its
own root. On the open output subtract the flat
matrix with the canonical path at each lifted
displacement, as in [Components §3](../overlap_adjoint_20261205/overlap_occupied_components_dec24.md).
The total subtraction vanishes since the undressed
free graph vanishes at every momentum and the
stationary displacement contains curvature. Both
terms of each subtraction carry the same lifted
spin character. Their complete length costs are
covered above. The other summands of $W$ are
the retained scalar difference and the compensated
unit gauge action of §3, with their true roots.
There is no factor of the inverse coupling on
the latter. Cutting at the stated connected
length is now bounded by spending the spare
exponent. Fixed prior derivatives, including
those required at a change of order, can be
taken at a smaller radius. This proves the
remaining assertions of §1.

## 6. Connected tree responses even for uncut windows

Here is a consequence that also allows a full
untruncated tree-dependent covariance in one of the
arguments. At $m\ge2$ fixed, let $T_i$ have bounds
(1), each with an anchor among its named indices,
and use the actual independent internal-tree prior
of (11.1) on the no-hole branch. The joint cumulant
over the tree choices, as a tensor with all these
indices, has the first bound of (1) with
\[
                   C_{m,c}\prod_{i=1}^m A_i                         \tag{4}
\]
at a smaller positive rate. In fact one may take
$A_i$ from **only the second bound** in (1) for
each argument. A scalar without any indices may
be obtained by summing the retained roots at the
end at cost proportional to the volume. The
statement also works coefficientwise for formal
even exterior expressions in the prescribed order.

To prove it, for a coefficient of $T_i$ with anchor
$y_i$ reveal the tree variables in order of increasing
distance from $y_i$, with a fixed tie rule. Write
the coefficient minus its expectation as the sum
of successive conditional expectation differences.
The difference at $v_i$ has magnitude at most
$q_{\alpha_i,v_i}(I_i)$. Indeed at fixed earlier
values the average over the remaining variables
is the same function of the value at $v_i$ in
both conditional expectations, in the second
one averaged over this value. This uses the
product law. Each difference depends only on
the ball of radius $d_i=d(y_i,v_i)$ about $y_i$.
The ordering may depend on the anchor of that
coefficient, even if the same physical tag occurs
in several coefficients.

Expand by multilinearity. A constant in one
slot drops out, as is seen by extracting the
multilinear coefficient of
$\log\mathbb E\prod_i(1+s_i T_i)$ at square-zero
commuting $s_i$. If the overlap graph of those
balls is disconnected the expectation factors
over its components and the same coefficient
is zero. In any case the partition formula from
the same logarithm bounds its magnitude by
$\sum_\pi (|\pi|-1)!$ times the product of the
difference bounds, where $\pi$ runs over set
partitions of the $m$ labels.

For a connected graph use a spanning tree of
overlaps. Put $h_i=\ell(S_i\cup\{v_i\})$.
Each edge $ij$ has $d(y_i,y_j)\le d_i+d_j
\le h_i+h_j$. The total length needed for
all surviving indices is at most $m\sum_i h_i$.
With a sufficiently small output rate there is
still a spare factor
\[
         \prod_{ij\ {\rm edge}}
                \exp[-c\,d(y_i,y_j)/(2m)]
\]
in the input weights. Root this finite graph
at a factor containing the fixed hit, summing
over its possible choices. At every other
factor fix its anchor, sum all its data using
the second bound of (1), then sum that anchor
against the displayed exponential towards its
parent. At the root use the same bound with
the indicated hit. This proves (4), including
sums over power series coefficients and
possible equalities of argument positions.
The proof did not declare full inverse columns
at distant roots independent.

For $m=2$ in particular, two complete first
coefficients each differing from a tree-independent
tensor by $O(e^{-c' r})$ in (1) give
$O(e^{-2c' r})$ before any further rate or
polynomial allowances. When only the sum over
a set of roots is tree-independent, first sum
that set on the **common indicator** and use
any surviving named argument as anchor. For
a homogeneous polynomial of fixed positive
degree such an argument can be named by
polarization. The second bound of (1) persists
under this summation by the triangle inequality
for the error. Its application to the difference
of the summed coefficient uses independence of
the ideal sum. The individual summands need
not have this property.


## 7. Returning to the actual local moments

For the unprofiled approximation, the axial
changes of coarse arguments and rotations of
fine slots at fixed Taylor order read paths of
length $O(1+r)$ with polynomially many choices
at each root. In an invariant scalar row $F$
the complete germ satisfies $F(G(X))=F(X)$
for the local gauge adjustment $G$. This
uses all colors in a window and the full
trace at its root. In a covariant expression
include the inverse endpoint changes before
using this identity. Consequently for a
classical row with no quadratic term the
third homogeneous term is unchanged under
$G_1$ and the fourth becomes
\[
              F_4(G_1)+DF_3(G_1)G_2 .
\]
These are the raw third and fourth terms,
respectively. If a suppressed second term
is present, its missing contributions are
exponentially small by §3 or §4. Indeed the
chain rule at fixed order adds only a fixed
number of paths from the root with total
length $C r$, at polynomial cost. For (1)
with a new hit on such a path, sum the
possible old roots within $C r$, and pay
$e^{c_{\rm new} C r}$ from the extra
exponential by first choosing $c_{\rm new}$
small. This argument includes a changed tag
in an active-coordinate mask. The same
argument for $W_1,W_2$ retains the term
from changing the frame of $W_1$ in the
second coefficient. Extending ordinary
arguments by zero outside the actual
rectangle is legitimate for the cut
formula. In the full one take the identity
for arbitrary torus arguments first and
estimate the removed lengths by §5. An
axial transformation across the whole
physical torus is unnecessary.

At fixed tree choices the connected contractions
of [the gauge comparison §§2–4](../mass_gap_u03_actual_stationary_fit_scalar_source_20261230/notes/U13-original-Lemma14-1-actual-gauge-two-cumulant-stationary-comparison-dec30.md)
and Mixed (3)–(5) now have their required input.
In each difference telescope a single cut error.
The connected contraction bound follows by
fixing an index at a leaf attachment and using
(1) inward as in §2. For a tree difference use
the factor on which the difference falls as
root if the changed cell is the prescribed hit.
The subtraction of the product of means must
precede this step. Otherwise two disjoint
Gaussian vertices could leave an unrestricted
sum over one volume.

For the subsequent tree covariance the first
gauge coefficient is the stationary cubic after
summing all roots, tree-independent by the slice
change of Stationary input §1. The occupied first
coefficient is already independent at its named
output root. Indeed root-fixing transformations
of the stationary fine solution take its
rectangular column into the same column in
the other fine gauge. The fine indices contract,
and the endpoint transformations are the identity
on coarse roots. The scalar has no linear term
by color invariance. Use (4) with the estimates
just proved. In the mixed term this includes
the product of conditional means without a
Gaussian cross pairing. Before enlargement
to common indicators, terms on distinct
indicators still require the support and
rare-event estimates of Generated §2. There
is no assertion of independent tree choices
in a repaired sector.

Thus the cut comparisons for the unmasked
first two conditional moments use actual
Taylor inputs, with the second-order shift
of the affine mean corrected by the negative
mixed covariance of Mixed (4). At a fixed
occupied root the errors relative to the
ideal moments have size
$C(1+r+\Upsilon)^C e^{-c' r}$ at a possibly
reduced rate. The comparison to the prescribed
stationary arrays has the additional spin
winding error of Stationary history §3.
The two terms in Mixed (5) with no external
gauge arguments remain, including the term
with four exterior letters. This calculation
does not remove them, evaluate a physical
supercharge matrix element or estimate an
integral on a failed patch.
