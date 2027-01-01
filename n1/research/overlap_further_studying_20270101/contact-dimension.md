# Power counting for completed physical clusters

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We sharpen the exponent $Bp$
of [Common domain (6)](common-domain.md) for Schwinger
readings with a fixed exterior. The issue is the position
of the numerical Taylor subtractions on scales **coarser**
than the small ball. Taking their absolute values at one
offset can lose a whole four powers. We take the actual
translation average there and keep the ordered nonscalar
prescription unchanged.

## 1. Completed sublists

Take the products of [Fixed period §3](fixed-period.md)
on the selected four-AP limits of [Volume currents](volume-currents.md).
A finite-dimensional physical field is inserted using a
fixed filtered section into the lists of original fields
and their derivatives. Choose the section consistently
on the cuts. At separated arguments all sections give
the same result. A statement about a completed coefficient
will use the actual chosen lifts. Use units $a_0=1$.
For $p$ insertions of weights $w_i$ in a ball of radius
$C a_j$, $j$ interior, take unnormalized smooth profiles
in mesh units. Their supports can overlap arbitrarily.
Put
\[
    M=a_j^{-1},\qquad d=\sum_i w_i,\qquad
    b_I=4+\sum_{i\in I}(w_i-4) ,
\]
where $I$ is any nonempty sublist. A lower weight in a
representative improves the bound. Profile derivatives
standing for derivative fields are taken before restriction
to a diagonal, by Fixed period §3. They cost their weight
in powers of $M$. Thus it suffices to treat the original
labels. We call the smeared product $P_o$ for center $o$.

For any fixed positive output order $u$ at least the
first field weight of the product parity, there is a
scalar plus a single centered insertion $Y_o$ on one
fixed unit-integral shape at the same scale. In the
coordinates of [Local flux (3)](flux-collapse.md), with
the unit taken as an actual number,
\[
 \begin{split}
     |Y_o|_{\rm mesh}&\le C_\epsilon M^{d-4p+\epsilon},\\
     |\omega((P_o-Y_o)W)|&\le
          C_{\epsilon,W} M^{d-4p+\epsilon-u-1+3/200} .              \tag{1}
 \end{split}
\]
The exterior can itself be a completed compact smooth
word a fixed positive distance away, or the unit.
The same choice works for any fixed finite collection.
In particular the scalar satisfies the first bound.
The estimates are uniform in a bounded family of shapes,
using finitely many mesh derivatives. The exponent
$\epsilon>0$ can be arbitrarily small. The fixed-box
cutoff limit and the increasing-box limit both precede
$j\to\infty$.

## 2. Isolating the numerical terms below the ball scale

Use $s$ for the scale index in Fixed period (2). In a first computation use the unaveraged
subtraction, **omitting** the numerical Taylor
counterterms on sets $|I|\ge2$ for $s<j$. Keep the
entire singleton subtraction at all scales. Call the
result $Z^{[j]}$, normalized by its original vacuum
and with the indicated square-zero marks on the
cluster. At each fixed $j$ this changes only finitely
many levels, by a numerical polynomial on a diagonal.
For exterior insertions leave the prescribed subtractions
there in force. We shall restore the omitted terms in §3.

Multiply the mark of input $i$ by $M^{4-w_i}$. The
following bounds on a scaled subset $I$ have an
arbitrarily small power loss, written $M^\varepsilon$.
One can reduce the input slacks for all subsets at
the beginning to pay for any fixed products of such
losses. Write $H_s=M_{0,s}$ and $D=H_s/M$ for
$s\ge j$. The profile length in the rooted norm of
[Columns (1)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md)
is $\rho_s=b_s^2/H_s$, where the single subscript
$b_s$ here is the cover parameter. Thus each mesh
profile costs only a scale polynomial for $s\ge j$.
By Fixed period (2) the scaled array and new number
at one root are bounded by
\[
          C_\varepsilon H_s^\varepsilon
                         D^{b_I-4} \times\text{a scale polynomial}. \tag{2}
\]
Indeed the marks supply $M^{4-b_I}$, and the norm
already pays $\rho_s$ per derivative, including
derivatives on a diagonal. The roots at cover $n$
number at most $C(1+n)^4(D+b_s)^4$. At $s=j$ the
total cost is therefore $M^{o(1)}$. Above $j$ the
growth in $D$ is polynomial, enough for a join with
any exterior separated by a fixed physical margin.

For the numbers retained at the merge we need the
**summed** bound. For $b_I<0$ the total at level $s$
is bounded by $C M^\varepsilon D^{b_I+\varepsilon}$
after absorbing scale polynomials with smaller slacks.
There is no subtraction in this case. An odd set
has no number. In the remaining nonsingleton case the
Taylor remainder through $b_I$ contributes a factor
\[
              C(1+n)^{b_I+1}D^{-b_I-1}
                             \times\text{a scale polynomial}.
\]
To verify it apply Taylor to the derivatives of total
order at most $b_I$, with the length $\rho_s$ in the
test norm and physical derivatives costing $M$ each.
Every higher derivative already has at least $b_I+1$
powers of $D^{-1}$. Failure of the short lift forces
$(1+n)\rho_s$ bounded below in physical units and
uses the same bound up to a scale polynomial. After
counting roots the power is $D^{-1+\varepsilon}$.
This is summable above $j$ and costs $C M^\varepsilon$.
The singleton numbers for those levels have been
subtracted entirely. In the balancing term at the
merge their pending numbers from below $j$ are also
bounded by $C M^\varepsilon$. Indeed the isolated
single array at $j$ has this total cost, and the
one-child total norm decays as $M_{s,j}^{-29/10}$
below $j$, with summable numerical extractions.
There are no pending Taylor subtractions in this
first computation.

This proves the input bounds at and above $j$ for
the completed merger of Common domain §5, with
$M^{4-w_i}$ in place of its cruder scaling and an
arbitrarily small additional mark factor $M^{-\varepsilon}$
to absorb the losses. Each subset, including its joint
counterterms, is scaled by the product of its mark
factors. At a first join across groups the support
gain of Volume currents (3) pays every fixed polynomial
in $D$. Below $j$ proper subsets have the one-child
total bound after the clump merger. The matched whole
difference has the stronger linear bound of Local
flux (4), the output solving the same single-insertion
system. Using the weights (5) there and the fixed
exterior group of Common domain §5 proves (1) for
this prescription after undoing the mark factors.
For the bound on the scalar or a stand-alone inner
moment use the same filled estimate without matching,
at radius $M^{-\varepsilon}X_j^{-C}$ on each scaled
mark below $j$, with $X_j=\exp(\lambda_j^7)$ as in
Local flux. The total bounds at $j$ and the one-child
decay give the one-cell estimate, including the
retained numbers and the summable further emissions.
It follows that every scaled inner moment and hence
every coefficient of $\log Z^{[j]}$ on these marks
is bounded by $C_\varepsilon M^\varepsilon$ after
the fixed-period cutoff limit, uniformly in the
retained periods. This applies also to translates
through one terminal cell, by the same support count
with the containing physical cell enlarged in advance.
## 3. Restoring the original scalar subtraction

Let $C_{<j}$ be just the omitted Taylor numbers, with
the sign that they enter the exponent negatively.
On the cluster marks the actual completed prescription
has logarithm
\[
                  P_N\log Z^{[j]}-P_N C_{<j},                      \tag{3}
\]
where $P_N$ averages over microscopic offsets in one
terminal cell. This is the exact microscopic identity
of [Translations (2)–(5)](../overlap_adjoint_20261205/overlap_schedule_translations_dec26.md):
the nonscalar starting exponent is transported under
translations by any microscopic lattice vector. The
same column coefficients occur at every root since
the child inverse uses every preimage and all relative
polynomial tests. The spin signs transport along with
the shifted arguments. Thus
$P_N\log Z^{[j]}-\log Z^{[j]}$ contains only scalar
subtraction differences. These are local on their
own sets. In particular none connects to a disjoint
exterior. At fixed $j$ all the omitted terms have
uniform bounds in cutoff depth on the finitely many
levels used, with constants allowed to depend on $j$.
The reflection step in §2 remains valid with the
omission. One can explicitly expand the finite
exponential restoring or removing the omitted terms
in each cell. The limit reflection forms are then
congruences of the original forms on sublists since
the omitted scalar is reflected with the field order
and never connects different cells. On compact
translation orbits at fixed $j$ the finite net argument
of Fixed period §3 applies also with this omission.
It follows from the stand-alone bounds at the end
of §2 that the first difference in (3) relative
to $\log Z^{[j]}$ costs at most $C_\varepsilon
M^\varepsilon$ on scaled marks after cutoff removal,
uniformly in the physical period.

We bound the second term of (3) **directly**. For a
Taylor term of degree $k\le b_I$ at $s<j$ the scaled
cost per root is bounded by
\[
     C M^{4-b_I}H_s^{b_I-4+\varepsilon}
                      (M/H_s)^k
\]
up to cover and scale polynomials. Indeed the profile
jet costs $M^k$ and the monomial in relative arguments
on the read has norm bounded by
$C(1+n)^{C} b_s^C H_s^{-k}$ in the same derivative
norm. Here the Taylor center is the single central
site of the root used in
[Products (8)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md).
Failure of the short lift gives no such subtraction.
For a root to contribute its center must be in the
translated support of the diagonal jet. There are
$O(H_s^4)$ candidate roots through one terminal cell,
up to the same harmless polynomials. For each one
the fraction of offsets is at most $C M^{-4}$, since
the support radius is $O(1/M)$ and the averaging
spacing is $1/H_N\le1/M$. Thus the bound after the
average is
\[
 C_\varepsilon M^{4-b_I}H_s^{b_I-4+\varepsilon}
             (M/H_s)^k H_s^4 M^{-4}
       = C_\varepsilon H_s^\varepsilon
                              (H_s/M)^{b_I-k}.                     \tag{4}
\]
Take a smaller $\varepsilon$ to pay for the scale
polynomials. The cover polynomials are summable by
the spare exponent and the geometric level sum is
at most $C_\varepsilon M^\varepsilon$, including
$k=b_I$. This estimate also works with the
microscopic shifts of the spin seam. It uses the
actual position of each Taylor evaluation. A term
without the average can be much larger.

Exponentiate the two scalar corrections on the cluster
marks. The coefficients are finite sums over partitions
of the corresponding subset, with scaled moments on
the remaining marks. Apply the preceding estimates with
sufficiently small slacks on every block. For a remaining
nonempty sublist use (1) of §2 at the same output order,
since only an even number in fermion parity was removed.
For an empty sublist take the constant itself. This
proves (1) with the original subtraction. The sums
for a joint smooth profile on a fixed mesh box follow
by a Fourier expansion after smooth localization, with
finitely many additional **mesh** derivatives. Indeed
a mode tuple grows at most polynomially in its indices
in the input seminorms, and the output order is fixed.
One can use a fixed single-field profile for all these
terms by the single-insertion matching of Local flux.
Take convergent subsequences of all coefficients for
the countable mode lists before summation.

## 4. A field-valued test for a total diagonal

We give the precise consequence for contact calculations.
Write $T$ for the actual completed insertion. An equality
below is tested against arbitrary fixed completed exteriors
separated from a neighborhood of the cluster. Suppose a
translation-covariant distribution $R$ on $p$ arguments
is supported on their total diagonal in these readings.
Suppose on joint mesh shapes it has (1) with $d$ in
place of the weight sum and the same field content.
Then
\[
  R(F)=\sum_{\alpha}
        O\left(V_\alpha;\
          (\partial_y^\alpha F)(x,x+y_2,\ldots,x+y_p)|_{y=0}
          \right),\qquad
  w(V_\alpha)\le d-4(p-1)-|\alpha|.                                \tag{5}
\]
Here the derivative acts on the indicated function of
$(x,y)$, the resulting test is in $x$, and the unit
has weight zero. Zero fields are understood below the
first available weights. The coefficients are unique
in the separated quotient and do not depend on the
exterior. It suffices that the expansion (1) is available
for every large fixed $u$ and each small positive slack.
We spell out the argument to distinguish an actual
local field from an arbitrary distribution on a diagonal.

For a fixed multi-index $\alpha$ use a smooth compact
shape $\Phi$ near the origin in the $p$ arguments
with
\[
     \Phi(x,x+y_2,\ldots,x+y_p)=
                   \chi(x)\,y^\alpha \rho(y)/\alpha!,
       \qquad \int \chi=1,\qquad \rho=1\text{ near }0 .
\]
Apply the expansion to its scaled translates
$\Phi(M(\cdot-o))$ and integrate in $o$ against
$M^{4-|\alpha|} g(o)\,do$. On the diagonal the only
normal jet is $\alpha$ and it is the convolution
of $g$ with the unit-mass rescaling of $\chi$.
This follows by changing variables in the center,
including the $M^{|\alpha|}$ from differentiating
the monomial. By support on the diagonal, the
result tends to the reading on the normal jet
$\alpha$ with test $g$. For example one may use a
fixed cutoff equal to one near the diagonal in
the integrated expression, since any two such
cutoffs give identical readings. The convolution
converges in every fixed test seminorm. All supports
here are in a fixed small patch away from the exterior.

By translation covariance take the same expansion
coefficients at every center in the integration. In
the original mesh proof choose them first at one
point for all exterior translations in a compact
set, then translate the limiting identity. The
bounded test estimates and the same subsequences
work for this use, as in Local flux §3. The error
after integration is bounded by
\[
            C M^{d-4(p-1)-|\alpha|-u-1+3/200+\epsilon}.
\]
Put $D=d-4(p-1)-|\alpha|$ and take $u>D+1$.
By Filtered charge (3) the output after integrating
has coefficient at weight $w$ bounded by
$C_\epsilon M^{D-w+\epsilon}$, including the
mesh volume on the output. For the scalar use (1)
directly. Taylor terms of order $k$ in the convolution
with the output shape are placed on the field by
distributional differentiation and cost an additional
$M^{-k}$. Thus every term with $w+k>D$ vanishes
for sufficiently small $\epsilon$, and the Taylor
remainder tends to zero by continuation to a fixed
sufficient order. We have produced a sequence of
fields through $D$ which converges in all separated
tests. A finite separating minor makes it convergent
in that field space. This also proves uniqueness
and independence of any auxiliary subsequences and
shapes. A single insertion null on separated tests
is null against the disjoint completed exterior
by the following version of simultaneous approximation.

In a Schwinger reading a completed group can be
approximated by finite sums of separated smooth words
in any open neighborhood of its projected supports,
simultaneously against finitely many disjoint completed
exteriors. To see this use induction on the group size.
On the near-total-diagonal partition of Common domain
§6 there are $O(M^4)$ terms supported in mesh balls.
Apply (1) to all, choosing $u>d+6$ to dominate the
sum. A joint profile on one piece has bounded scaled
seminorms because the partition is in mesh units.
The sum of replacement errors tends to zero. For
each fixed mesh the complement can be partitioned
into finitely many patches each having two nonempty
subgroups with disjoint projections. Approximate each
joint test by finite sums of tensor tests between
the subgroups in the finite distribution seminorms.
Apply the induction to the first subgroup keeping
the second as an extra exterior. Apply it to the
second against all of the resulting finitely many
words. Tolerances at a fixed mesh can be arbitrarily
small. This proves the assertion without requiring
a common hyperplane between the groups. The same
argument applies in the presence of any fixed
finite collection of shells in the exterior.

Finally on each compact patch a distribution supported
on the diagonal is determined by finitely many normal
jets. Indeed multiply a test with all normal derivatives
through its distribution order vanishing there by
a cutoff of width $\sigma$ about the diagonal. The
bounded-order seminorm tends to zero by Taylor's
formula, including the powers from differentiating
the cutoff. Apply the result for single jets. Regardless
of this initial order, all jets with $D<0$ have just
been shown to give zero. A partition of unity proves
(5) on the original supports.
