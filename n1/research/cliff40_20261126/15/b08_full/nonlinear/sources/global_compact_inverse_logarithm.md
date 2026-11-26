# Complete compact-background atoms for the Wilson fine inverse and Pfaffian

**24 November 2026. Author: GPT-6 Astra Pro, compact agent, operated by
Li Botao. Reviewed theorem at the scope stated below.**

Separate AI scope review:
[compact_atom_independent_review.md](../extraction/compact_atom_independent_review.md).

This result concerns the actual first Wilson–Majorana block on every compact
gauge field, before compact gauge integration. Its coefficients are functions
of specified finite connected sets of compact links. Their norms take the
supremum over those entire compact sets. This is stronger in one particular
respect than a Taylor bound about an arbitrary fixed compact center: the
dependence of the center itself is localized here.

The source input is
[`gap_and_locality.md`](../../stage30_20261124/wilson/fine/gap_and_locality.md),
and the finite-polynomial mechanism is adapted from
[`finite_support_inverse_logarithm.md`](../../stage35_followup_20261124/sources/finite_support_inverse_logarithm.md).
The additional compact supremum is paid explicitly by a fourth-power
endpoint count. No passage from a supremum of a sum to a sum of suprema is
used.

## 1. Domain, complete operator, and uniform complex accretivity

Use an arbitrary finite periodic four-dimensional lattice compatible with
the side-three cell partition. The four periods need not be equal. Use
the stated periodic spatial and antiperiodic temporal fermion boundary
conditions. The operator estimates also hold for the periodic spin
structure without claiming the separate thermal positivity statement.
All twelve spin/color coordinates at every fine site are present.

Use the existing complete operators

\[
 L(U,m)=D_W(U,m)+Q^\dagger Q,
 \qquad G(U,m)=L(U,m)^{-1},
 \qquad |m|\le1/2592 .                                      \tag{1}
\]

The full forest average has all 81 sites per cell, each with coefficient
`1/9`. The proved covariant cell inequality gives

\[
 \operatorname{Re}L(U,m)\ge\frac1{2592}\mathbf1 .              \tag{2}
\]

This holds on the entire compact domain. In particular no bound on a
plaquette, no small coarse curvature, and no inverse of `D_W` is needed.

For completeness, each of the four operators
`(1-gamma_mu)T_mu/2+(1+gamma_mu)T_mu^dagger/2` has norm one:
its two terms act on the two orthogonal eigenspaces of `gamma_mu`, and
the shifts commute with that spin matrix. Hence

\[
 \|D_W\|\le 8+1/2592,
 \qquad \|L\|\le9+1/2592 .                                 \tag{3}
\]

Retain the notation `M=2592`. About any original compact center, vary every
link by left multiplication by its complex Pauli exponential. At complex
arguments every inverse transport is continued algebraically, not by
complex conjugation. For this note take the component radius

\[
 \rho=\frac1{4096M},\qquad c=\frac1{2M},\qquad H=10 .         \tag{4}
\]

The Euclidean norm of the three coordinates is at most
`sqrt(3) rho < 1/(1024M)`. The complete hopping and forest paths therefore
give, by the bound in the source gap proof,

\[
 \|L(z)-L(0)\|\le\frac3{32M},\qquad
 \operatorname{Re}L(z)\ge c\mathbf1,\qquad
 \|L(z)\|\le9+\frac{35}{32M}<H .                            \tag{5}
\]

These are simultaneous bounds when all link coordinates vary in their
polydiscs, about every real compact center. The complex chart is an
estimate on the unchanged real integral.

The same estimates hold for additive Pauli coordinates about a fixed
real logarithm: replace a relative link `exp(v_e)` by `exp(v_e+z_e)`.
The Duhamel expansion has unitary real transport factors between the
complex insertions, and its sum is bounded by the same exponential of
the insertion norm. Thus no inverse derivative of a principal logarithm
is used, including at its boundary. This version applies when a shifted
stationary coordinate and a whitening map are used later.

## 2. Connected compact coefficient norms

An atom is a complete twelve-by-twelve matrix block depending only on
the oriented links of a declared finite connected set of fine sites.
The declared set contains both matrix endpoints and both endpoints of
every link on which the atom depends. Declaring a larger connected set
is allowed. A scalar atom has the analogous meaning without matrix
endpoints.

For one such atom, form the sum of the norms of all its Taylor
coefficients, with radius `s` for every link component; then take the
supremum over all real compact centers on its declared support. The
matrix coefficient norm is the operator norm of the complete twelve
dimensional block. This convention retains every spin/color coefficient;
conversion to the sum of absolute scalar entries costs at most 144.

The weighted row norm is the larger of the row and column sums of these
individual compact coefficient norms, each multiplied by
`exp(a times its support cardinality)`. The rooted norm is the supremum
over fine sites of the sum of the same weights and atom norms over all
matrix endpoints and atoms whose declared support contains that site.
For scalar atoms only this last definition is needed.

An atom in a product joins at the summed matrix endpoint. Its support is
the union of the two supports and is connected. The coefficient norm is
submultiplicative, and a chosen root belongs to at least one of the two
supports. Consequently

\[
 \begin{aligned}
 \operatorname{row}(AB)&\le\operatorname{row}(A)
                                  \operatorname{row}(B),\\
 \operatorname{root}(AB)&\le\operatorname{root}(A)
                                  \operatorname{row}(B)
                   +\operatorname{row}(A)\operatorname{root}(B).
 \end{aligned}                                                \tag{6}
\]

These estimates apply to sums of separately compact-supremum-bounded
atoms. They do not require the maximizing compact center to be the same
for two different atoms.

## 3. A fixed polynomial that is small in this stronger norm

Every hopping atom has length one. Every atom of `Q^dagger Q` is the
two root paths, with total length at most sixteen. Its coefficient is
`1/81`; its endpoints and its entire gauge dependence lie on those paths.
This statement includes seam signs and all repeated or winding paths
on small periodic lattices. It is enough to use the finite range
`ell=16` for both endpoint motion and gauge dependence.

Use the existing finite-polynomial notation with the following constants:

\[
 \lambda=\frac{2H^2}{c},\qquad
 q=\sqrt{1-\frac{c^2}{4H^2}},\qquad
 S=\mathbf1-L/\lambda .                                    \tag{7}
\]

Equations (5) imply

\[
 \|Sv\|^2
 \le\left(1-\frac{2c}{\lambda}
                   +\frac{H^2}{\lambda^2}\right)\|v\|^2
 \le q^2\|v\|^2,
 \qquad \|S^n\|\le q^n.                                   \tag{8}
\]

The bound holds uniformly in every simultaneous complex polydisc of
section 1. A block of `S^n` is zero unless its endpoints are within
`16n` fine edges. Its full compact dependence lies in the coordinate
box of radius `16n` about its initial endpoint. The power is kept as
one matrix coefficient while using (8); it is not expanded into paths
before the spectral cancellation has been used.

Choose once a positive integer `N` such that

\[
                  (32N+1)^4q^N\le\frac1{32}.                \tag{9}
\]

This is a finite explicit choice independent of the volume. For example,
one may take the least positive integer satisfying (9); existence follows
from `0<q<1` and exponential decay against a fourth-degree polynomial.
Fix, before the coupling or volume,

\[
 V_N=(64N+3)^4,\qquad D_N=12V_N,
 \qquad 0<s\le\frac{\rho}{4D_N},\qquad
 0<a\le\min\left\{1,\frac{\log(4/3)}{V_N}\right\}.          \tag{10}
\]

Assign every block of each power through `N` a fixed coordinate box about
its initial endpoint with radius `16N+1`. Its support cardinality and
the number of possible initial endpoints whose assigned box contains
a chosen root are each at most `V_N`. A column's relevant boxes fit in
the radius `32N+1` box about its final endpoint. There are at most `D_N`
complex coordinates to consider in either case. Quotienting a box to a
finite torus preserves connectedness and only reduces these counts.

For any individual block, Cauchy's coefficient estimate and (8) give

\[
 \sup_{U}\sum_\alpha s^{|\alpha|}
          \|[z^\alpha]S^n(U;z)(x,y)\|
 \le (1-s/\rho)^{-D_N}q^n<2q^n .                            \tag{11}
\]

There are at most `(32n+1)^4` nonzero endpoint blocks. Thus summing the
**individual** compact suprema and then using the support weight gives

\[
 \operatorname{row}(S^n)
 \le\frac83(32n+1)^4q^n\quad(0\le n\le N).                  \tag{12}
\]

The fourth power in (12) is deliberate. A Hilbert–Schmidt estimate of
a row at one common compact center would not justify replacing that
power by two in the present norm.

Define the positive finite bound

\[
 B_{16}=\frac{33^4}{\lambda}
              \frac{1+11q+11q^2+q^3}{(1-q)^5},\qquad
 T=\lambda^{-1}\sum_{n=0}^{N-1}S^n .                        \tag{13}
\]

Here `(32n+1)^4 <= 33^4(n+1)^4`, and the exact power-series sum is
`sum_(n>=0) (n+1)^4 q^n=(1+11q+11q^2+q^3)/(1-q)^5`.
Equations (9) and (12) therefore prove

\[
 \begin{array}{ll}
 \operatorname{row}(T)\le\dfrac83 B_{16},&
 \operatorname{root}(T)\le V_N\dfrac83 B_{16},\\[2mm]
 \operatorname{row}(S^N)\le\dfrac1{12},&
 \operatorname{root}(S^N)\le\dfrac{V_N}{12}.
 \end{array}                                                 \tag{14}
\]

## 4. The full inverse, with every long chain retained

The exact finite-polynomial identity is

\[
 LT=\mathbf1-S^N,\qquad
 \boxed{G=T\sum_{k=0}^{\infty}(S^N)^k.}                     \tag{15}
\]

Every atom in the last series is a connected union of its complete
fixed boxes. Its possible repeated paths and winding contributions are
retained. Equation (14) proves absolute convergence in the compact
coefficient norm; no physical operator has been truncated. Summing the
row and every possible root placement gives

\[
 \boxed{\begin{aligned}
 \operatorname{row}(G)&\le
                       \frac{12}{11}\frac83 B_{16},\\
 \operatorname{root}(G)&\le
                  \left(\frac{12}{11}\right)^2
                             V_N\frac83 B_{16}.
 \end{aligned}}                                             \tag{16}
\]

For the second inequality, the term with `k` blocks has `k+1` possible
rooted factors. Its bound is `V_N (8/3) B_16 (k+1) 12^(-k)`,
and the sum of `(k+1)12^(-k)` is exactly `(12/11)^2`.

## 5. The absolute scalar logarithm and oriented Pfaffian

The principal matrix logarithm exists by (5). Since `L=lambda(1-S)`
and `||S||<1`, its exact grouped expansion is

\[
 \operatorname{Tr}\operatorname{Log}L
 =12V\log\lambda
   -\sum_{r=1}^{N}\sum_{k=0}^{\infty}
       \frac{\operatorname{Tr}[S^r(S^N)^k]}{kN+r}.             \tag{17}
\]

Every positive power appears exactly once. Its support is connected
because the matrix path closes at the traced endpoint. The constant
term is a singleton scalar atom `12 log(lambda)` at every fine site.
It is retained, with its full extensive value.

Dropping only the denominator for an upper estimate, using (12)–(14),
and allowing every root placement gives the following scalar rooted bound:

\[
 \boxed{
 \operatorname{root}(\operatorname{Tr}\operatorname{Log}L)
 \le 12e^a|\log\lambda|
    +12V_N\frac83\lambda B_{16}
                         \left(\frac{12}{11}\right)^2 .}    \tag{18}
\]

The factor twelve is the complete block trace bound. The inner sums
in (17) converge absolutely in this rooted norm. The bound is enormous
but finite and independent of the compact background and volume.

The Majorana relations give `L^T C=C L`. Along
`(1-t)1+tL`, for `0<=t<=1`, the matrix remains accretive and the charge
relation persists. Its oriented normalized Pfaffian starts at one and
never vanishes. Therefore the exact branch and scalar are

\[
 \boxed{
 \mathcal W_f(U,m)=\frac{\operatorname{Pf}(CL)}{\operatorname{Pf}C}
  =\exp\left[\frac12\operatorname{Tr}\operatorname{Log}L\right].}
                                                               \tag{19}
\]

It is positive on real compact fields by the adjoint-real Wilson
relations. The complete connected scalar atom bound for `log W_f`
is one half of (18). No vacuum subtraction, selected determinant,
or omitted eigenvalue occurs.

When a real scalar interaction is needed, replace each scalar atom on
real compact fields by its real part. The sum is unchanged because
`log W_f` is real. Its analytic continuation is the average of the atom
and its conjugate-reflected analytic continuation about the compact real
form. This operation preserves support and does not enlarge its compact
coefficient norm. Thus the scalar decomposition can be chosen real
without an additional constant.

## 6. Exact same-exterior cancellation and separated changes

Let `I` be any finite set of changed positive fine links, of arbitrary
shape. Let two compact configurations agree off `I`. Every atom in
(17) whose declared support contains no changed link is identical
on those two configurations and cancels exactly in their difference.
In particular, the singleton scalar constants cancel, although they
were present in both absolute partition functions.

Write `root(log W_f)` for the explicit upper bound obtained from (18)
by division by two. Summing a surviving atom through a tail of a
changed link, and using the triangle inequality for its two values,
gives

\[
 \left|\log\frac{\mathcal W_f(U,m)}{\mathcal W_f(U',m)}\right|
 \le 2|I|\operatorname{root}(\log\mathcal W_f).               \tag{20}
\]

There is no factor of exterior volume. The earlier finite-rank estimate
`25920^(4|I|)` is quantitatively much better for (20) alone. The new
content is that its logarithm has actual local compact activities with
the support weights of (18).

For two disjoint sets `I` and `J`, form the four configurations with
neither, either, or both changes, always using the same exterior.
The alternating difference is denoted by `Delta_I Delta_J` only in
the next display. An atom cancels unless its support meets both sets.
If the distance between the two sets of link tails is their periodic
fine graph distance, a connected surviving support has cardinality
at least that distance plus one. Thus

\[
 \boxed{
 |\Delta_I\Delta_J\log\mathcal W_f|
 \le 4\min\{|I|,|J|\}\operatorname{root}(\log\mathcal W_f)
       e^{-a(\operatorname{dist}(I,J)+1)}.}                   \tag{21}
\]

This is a deterministic difference estimate for the full fine
Pfaffian, uniformly in every possibly rough exterior. It is not an
estimate of the probability of that rough exterior or a gauge
covariance theorem.

## 7. The actual forest variables and all coarse backgrounds

The proof may be applied in the original compact coordinates, or
directly after the exact forest change with all 80 forest links fixed
to identity in the transformed fine matrix. In the latter description
the 80 independent nonroot Haar orbit variables per cell remain in the
measure and in every transformed original source. They have unit
Jacobian, not zero measure. The nonforest matrix has all 244 independent
SU(2) links per cell, including all 108 boundary-crossing links.

The complete fine matrix is conjugated by the original adjoint gauge
rotations. Its Pfaffian scalar is unchanged; its source kernels transform
at their actual endpoints. No orbit variable is dropped from a marked
source. A fixed root frame is a parameter with unitary covariance.

At any compact coarse field, use the exact staircase refinement `E(bar U)`
and write every nonforest link as `E_e R_e`. As `R_e` ranges over SU(2),
so does the complete nonforest link. Equations (2)–(21) therefore hold
uniformly for every coarse field, including curved fields and winding
holonomies. The unit Haar change leaves all normalizations exact.
This statement needs no small-curvature assumption because it concerns
the bare fine Wilson matrix, not a general later-scale reference.

The image of a connected fine support in the cell graph is connected.
Its cell cardinality does not exceed its fine cardinality. A rooted
cell estimate costs at most 81 times the fine rooted estimate, by
summing over the 81 possible fine roots in that cell. This gives an
explicit spatial conversion for arbitrary cell-shaped defect sets.

## 8. Scope and next use

Equations (15)–(21) prove actual compact-background locality of the
complete bare fine inverse and logarithm. The companion
[`global_compact_sources_and_surgery.md`](global_compact_sources_and_surgery.md)
uses these atoms for every retained and original-source coefficient,
including the complete contact quadratic.

The theorem does not construct normalized connected activities after
compact gauge integration. It does not remove the gauge collar energy,
prove C07 pair separation, close C12, or establish an interacting
scale trajectory. It is not a theorem for every member of the C11
small-chart input class: that class admits globally uncontrolled compact
perturbations. Later-scale application needs the corresponding full
compact accretivity and connected-atom hypotheses.

Finally, `W_f` is the fine lifted Pfaffian. Integrating the retained
field introduces its complete coarse Pfaffian. A physical source-free
gauge marginal contains that factor and its own normalization; it is
not identified with the positive fine lifted law here.
