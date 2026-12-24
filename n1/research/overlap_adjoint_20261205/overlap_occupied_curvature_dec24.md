# Local transfer through a curved pair of gauge fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C17, C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use the [two columns](overlap_occupied_bands_dec24.md),
[inverse and ends](overlap_occupied_ends_dec24.md) and
[rectangular determinant](overlap_occupied_determinant_dec24.md)
through **bc087ab7ed05634d52d366768260af96936680f7**.
This is a curved, all-width version of the angle and contraction
calculation of [November §119, Lemma 119.2 and (119.18)–(119.21)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
The powers below are upper bounds chosen to allow a common
threshold. They do not describe an optimal domain.

## 1. Pairs and local norms

Keep all aliases in a cell of side $L$ in fine lattice units.
Anchor a coarse site at its fine root. Compare each coarse link
with the ordered straight fine path between roots. Let $\delta$
bound both fundamental plaquette defects and the fundamental
operator-norm differences of the compared links. Use the original
fine and coarse spin signs from the same flat spin line. In a
cell crossing a seam use the signed relabeling of the fine slots.
Take the actual chain column of [chain (7)](overlap_occupied_chain_dec24.md)
over the full width ratio $L$, with its actual composed paths,
or the smooth column of bands (1) with the coordinate orders
averaged. Each actual tree path has length at most $4(L-1)$:
each displacement digit from $0,1,2$ is read at its own ternary
place. The smooth column uses at most $8(L-1)$ fine links per
path. The paths include their winding signs. An additional
constant factor on the column, such as the scalar wave factor
in (118.14), may differ from one by at most $\delta$.

For a matrix decompose each entry into terms with connected
read sets containing its two endpoints. Count the number of
fine steps used to connect the sites and read the links as
length $d$, including the whole connecting fine segment
and the coarse link for any coarse hop. Use zero for a single
site. Extra lengths may be retained. For each term take its
supremum on the indicated pairs, times $e^{a d}$, and sum
over terms and the second endpoint at fixed first endpoint,
or over terms and the first endpoint at fixed second. Use
the larger supremum as the matrix bound at rate $a$.
The norm denotes the infimum of these bounds over such
decompositions. Fixed spin and color multiplicities can
equivalently be grouped into matrix entries of bounded size.
Concatenating the supports proves submultiplicativity.
At any smaller positive rate a site-hit estimate follows:
for a term reading a given site its first endpoint lies
within distance $d$ of it, with at most $C(1+d)^4$
possible sites. Summing by length with the spare exponential
gives the bound also on arbitrary periods with all paths
retained. Lengths on the two lattices use the indicated
fine embedding. We allow a fixed multiplicative increase
in recorded lengths for paths in the comparison proof,
paid by decreasing $a$.

Let $P=P_M(V)$ and $H=P_{LM}(U)$ be the fine and coarse
bands for the input and output links, respectively. Allow
a quaternionic graph $B=1+C_{\rm gr}$ of rectangular §2
with $\|C_{\rm gr}\|_a\le\delta$ at the rate below.
The only graph assumption for derivatives is that the
corresponding differentiated kernels have finite uniform
bounds at that rate.

There exist $c_0,c_1,C>0$ independent of $L,M$ and the
periods, such that with
$$
                 a=c_0 L^{-3},\qquad
          0\le\delta\le c_1 L^{-200},                               \tag{1}
$$
the following conclusions hold.

* The matrix $A$ of rectangular (3) is an isomorphism.
  Its real Hilbert-space calculation on the complex spinors
  gives $\|A^{-1}\|_{\rm op}\le CL$.
  The coefficient (4) there is strictly positive.
  Its logarithm is an extensive sum of local terms with a
  bounded site-hit sum at fixed $L$ and smaller positive rate.
* The graph $Y$, internal projection, particle and hole ends of
  rectangular (5)–(7) have local expansions. The graph obeys
  $\|Y\|_a\le C\delta L^{180}$. The two ends sum at fixed
  **fine** site to at most $CL^{-3/2}$, and at fixed coarse
  site to at most $CL^{5/2}$, in the weighted expansion.
  The internal projection has both matrix bounds at most
  $CL^{100}$.
* All these local estimates admit each fixed finite number
  of link derivatives, including the first six, at a smaller
  rate, with constants allowed to depend on $L$, the derivative
  order and the graph derivative bounds. At fixed $L$ they
  are independent of the volume and the accumulated width.
  For physical links the undifferentiated estimates precede
  that choice of derivative constants.

## 2. Covariantization with a scale budget

A free cell matrix is translation invariant in cell coordinates.
Transport its convolution coefficients along coordinate paths
between the actual endpoints on the fine cover, retaining their
spin signs. Use the notation $\mathcal V$ for this linear
operation with a common sorted path choice (or the average
over coordinate orders). Diagonal zero-displacement entries
get the identity path. A function with two endpoints at
relative cell displacement $z$ uses length at most
$C L(1+|z|_1)$. We retain the coarse endpoints on the
same fine roots. The extra coarse-edge reads in a comparison
join to these paths.

Suppose the free cell symbol is bounded in operator norm by
$D$ on a strip of width $c/L^2$ in each coarse momentum.
Its matrix coefficients have norm at most
$D e^{-c'|z|_1/L^2}$ at a smaller contour. There are at most
$CL^4$ indices per cell. The two matrix sums with an additional
factor $[L(1+|z|_1)]^j$, $j=0,1,2$, are at most
$$
                        C_j D L^{12+3j}                              \tag{2}
$$
at the rate in (1) on choosing $c_0$ sufficiently small.
Indeed the sum of $(1+|z|_1)^j$ against the remaining
exponential is at most $C_j L^{8+2j}$. This also allows
the whole comparison path and the paths in its sorting.

For a product of two such symbols, replace the two transports
by the direct transport of the product coefficient. On the
cover, sorting and canceling signed steps costs at most
the square of the total length in swaps. A swap costs
$2\delta$ on adjoint color. The difference itself reads
only the two paths and the direct path, even when the bound
uses a filling. Each coarse hop can first be replaced by
its straight path at cost $2\delta$. These replacements do
not change the displacement or total spin sign. Thus
$$
 \|\mathcal V(F_1)\mathcal V(F_2)
                       -\mathcal V(F_1F_2)\|_a
                   \le C D_1 D_2\delta L^{30}.                      \tag{3}
$$
Use (2) with exponents two and zero in either order.
More generally $k$ factors of bounded symbols cost
$C_k\delta L^{12k+6}$ in the difference, by the square
of the sum bound with $k$ fixed. The same argument pays
for changing the order of any single path or its anchor
within the stated length bounds.

The undressed projections on the two lattices differ from
their corresponding $\mathcal V$ lifts by at most
$C\delta L^{18}$ each. Here are details of the analytic
part of this estimate. Before the cell decomposition use
the common exponential strip of bands §2 on the individual
lattice. For $M>1$ the transported involution has square
$1+R$ where both ordinary single-lattice matrix sums of
$R$ at a fixed positive rate are at most $C\delta$ by
the same cancellation as (3). The power series of
$(1+R)^{-1/2}$ then produces an error at most $C'\delta$
in these sums. For the Wilson projection use contours
separated from the two spectral intervals at identity and
surrounding the positive interval alone. The free resolvents
have a common strip and bounded norm by the free gap and
compactness. Their lifts are approximate resolvents of the
actual Wilson operator with error at most $C\delta$ by
(3) at the individual lattice scale. Correcting by a
geometric series and integrating the contour gives the
same $C'\delta$ bound. The gap persists by the original
Wilson collar estimate. Embedding these sums in the cell
norm does not enlarge the number of actual sites per row,
and (1) pays coarse lengths. Replacing the remaining paths
by the common cell lifts costs at most $C\delta L^{18}$
by (2). The same error bound holds for $A_F,A_G$ in
rectangular (1) and their adjoints, including the possible
wave perturbation, by the actual paths in §1. Adjoints
reverse the paths, which can be included in (3).

For clarity, the free inputs used here have bounded cell
symbol norms even on a strip of width independent of $L$.
For the fine projection, on the real cube the change of
basis is the unitary alias transform. After continuing,
the transform and its inverse acquire opposite diagonal
offset multipliers with norms at most $e^{4|\operatorname{Im}p|_\infty}$.
The fine alias projection itself uses the common strip of
bands §2. For the two rectangular maps the same assertion
follows by summing the squared bounds of end equation (2)
for the alias weights. The adjoint on the real cube uses
the reflected continuation. On any smaller strip all first
derivatives in coarse momentum are consequently bounded
by a common constant.

## 3. Both compression gaps

In the full space $F\oplus G$ let
$\mathcal P=P\oplus(1-H)$ and use the row
$R=(A_F B,\ A_G)$. The two fixed-space Gram matrices are
$$
       Z=R\mathcal P R^\dagger,\qquad
       Z'=\mathcal P R^\dagger R\mathcal P+1-\mathcal P .             \tag{4}
$$
Their free versions at zero displacement of the graph
and unit wave factor have spectra in $[cL^{-2},C]$
by end (4). For a complex number $z$ at distance at
least $c' L^{-2}$ from this interval on a bounded
contour enclosing it, the free resolvents have operator
norm at most $C' L^2$ in a strip $c''/L^2$.
This follows from the first derivative bound in §2 and
a Neumann expansion. The same applies on the real
interval $0\le z\le c L^{-2}/2$ and at a fixed upper
endpoint outside the spectrum. Choose the enclosing
contour inside the right half-plane with length bounded
independently of $L$ and $|z|\ge c'L^{-2}$.

For either matrix in (4), write $Z_0$ here only for its
free cell symbol. The bounds of §2 and at most four
factors in the undressed products give
$$
  \|Z-\mathcal V(Z_0)\|_a\le C\delta L^{54},\qquad
  \|\mathcal V((Z_0-z)^{-1})\|_a\le C L^{14}.                       \tag{5}
$$
Factors of $C_{\rm gr}$ cost at most $\delta$ each.
In the resolvent product use (3) for the two free symbols,
with $D_2\le CL^2$. Thus the error relative to the identity
is at most $C\delta L^{68}$. Choose $c_1$ in (1) so this
is at most $1/2$. A geometric series gives
$$
 \|(Z-z)^{-1}\|_a\le C L^{14},\qquad
 \|(Z-z)^{-1}-\mathcal V((Z_0-z)^{-1})\|_a
                                  \le C\delta L^{82}.               \tag{6}
$$
These estimates also hold for $Z'$. The real interval
in the resolvent set and positivity give the lower bound
$c L^{-2}/2$ for each real-field Gram. The upper spectral
endpoint can be chosen uniformly since $P,H$ are orthogonal
projections, $B$ is bounded, and the column has bounded
operator norm: its absolute row and column sums are
at most $CL^{3/2}$ and $CL^{-5/2}$ in one order by the
box or convolution weights. This uses nonnegative free
averaging weights and unitary transports before taking
absolute values. Increase the contour's right endpoint
accordingly. The first Gram gives surjectivity and the
second injectivity on $\operatorname{ran}\mathcal P$.
This proves the asserted rank equality and the inverse
operator bound. In particular there is no assumption
of an invertible physical vacuum pairing.

For quaternionic data rectangular (4) now gives
$\lambda>0$. Its logarithm is half the trace of $\log Z$.
Use (6) on the contour, where the principal logarithm
is bounded by $C(1+\log L)$. Rooting the diagonal in
the trace gives a local extensive sum, including the
field-independent constant. The site-hit estimate of §1
applies after reducing the rate. If a later perturbation
is complex, its logarithm is continued from this real
branch as in rectangular §2.

## 4. Graph, letters and derivatives

The component rows of $\mathcal P R^\dagger Z^{-1}$ are
exactly $K,T$ of rectangular §2. Substitute them in
rectangular (5)–(7). In each product there is one inverse
and at most six ordinary bounded-symbol factors, with
additional graph corrections bounded by $\delta$.
Thus the matrix norm is at most $CL^{14+6\cdot12}$
up to a constant. Its difference from the covariantized
free expression costs at most $C\delta L^{180}$:
the inverse error costs $C\delta L^{82+6\cdot12}$,
the other replacement errors cost at most
$C\delta L^{14+18+5\cdot12}$, and the last path grouping
costs at most $C\delta L^{2+7\cdot12+6}$.
The free graph vanishes by end (5). For the free ends
use the sharper end (8) on their direct lifts. The
exponential length weight and any fixed power of coarse
displacement fit in its exponential reserve. There are
$L^4$ choices of offset for the reverse sum. The
perturbation bound with (1) preserves both claimed end bounds.
This proves the undifferentiated assertions.

For any fixed number of real link derivatives use the
product rule on the transported kernels. Each derivative
costs a constant times a polynomial in the path length,
paid at a smaller positive rate. For the finite grouping
differences one differentiates the actual difference
expression, with no smallness assertion on its derivatives.
For a product of $j$ copies of an error of value norm
at most $1/2$, at order $k$ at most $k$ factors are
differentiated. The derivative sum is bounded by a fixed
constant at that order times $(1+j)^k 2^{-(j-k)}$
for $j\ge k$. This proves termwise convergence in (6)
and in the projection series, and the differentiated
logarithm follows by contour integration. Marked link
positions and directions growing quadratically from
an endpoint only cost additional fixed length polynomials.
This establishes the claimed derivative statement, with
the input graph derivative hypothesis of §1.

These are bounds for one curved transfer on the stated
pair domain. The gauge activity and the physical source
integral must still pay for failing this domain. The smooth
stencil does not replace a measured box on that complement.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
