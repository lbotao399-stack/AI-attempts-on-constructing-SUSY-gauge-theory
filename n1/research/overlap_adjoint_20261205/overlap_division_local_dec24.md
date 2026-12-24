# A marked step with a specified label and no volume factor

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2, C17 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Input **9b06a37e3177aee93f73b9c17b3df7a0cebeacc8**.
Use the actual real trajectory of [reset (1)](overlap_occupied_reset_dec24.md)
and [trajectory §2](overlap_occupied_trajectory_dec24.md).
Here we adapt [November §126.2](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
A marked scalar need not have zero affine-pair Hessian.
A marked two-leg term need not be a particle–hole pair.
We need an estimate even with a large number of distinct
insertions.

## 1. Arrays and norms

Use $y=x+\ell$, $b=b(x)$, $g=y^{-1/2}$, $t=\tau(y)$, $t'=\tau(x)$,
$S_y$ and the conventions for a scale polynomial $p$ of
[components §1](overlap_occupied_components_dec24.md),
blob **78e89b5f5123d3c7a9104642d7f2c4751a5217e4**.
In particular $p$ can increase finitely many times and
$p y^{-u}\to0$ for each fixed $u>0$. The unmarked parameters,
scalar, graph, arrays and tests are fixed at their fitted
values. Work in commuting variables indexed by a finite list
of labels, one variable per label with square zero. The norm
in the label variables is the sum of absolute coefficients
times products of nonnegative radii. In particular:

* A coefficient has a **set** $M$ of labels. Multiplication
  uses disjoint unions, giving zero on an overlap.
  Independent unrestricted positive sums majorize this
  algebra, also after multiplying each radius by its own
  positive factor.
* The part of a product containing a specified label $j$
  is majorized by putting $j$ in one factor and summing
  all possibilities for that factor. The remaining factors
  may use their full sums. The two rules also apply to
  iterated normal products of even exterior coefficients.

Assign each label a site. On output replace it by the
parent site. A marked input has nonempty $M$ and is an
increment in the regular **exponent** or in the exceptional
**packing coefficient**, with exactly the same predicates as
[the original arrays](overlap_occupied_startup_dec24.md).
In the latter case it has a nonempty assigned set of flags.
An increment on $X$ contains every label site of $M$ in $X$.
All increments are even and gauge covariant, with the full
coefficient including its slots a singlet. The charge of each
label is zero or two modulo four. The creator count minus
removal count in a term is the sum of these charges modulo
four. On short regular supports, $n_{b(y)}(X)<m_L$ with
$m_L=\min\{m\ge1:m^3\ge L\}$, the scalar entry vanishes
at identity. There are no other jet conditions on marked
terms. As in [lifts §1](overlap_occupied_lifts_dec24.md),
take tensors with their path and stencil data before resolving
individual coordinates for the estimate.

For the regular coefficient use the old norm of components
§1 with anchor the site of the first label of $M$ in a fixed
order. This includes the six gauge derivatives, letter weight
$h$ and the second moment of the farthest slot. For the
exceptional coefficient use its value norm, including the
letter weights as in components. Denote the resulting costs
including label radii, **before** the cover exponent, by $c_i$
for the individual entries, with support $X_i$ and label set
$M_i$. Keep the sums over the actual branches as in the
unmarked norms. For $n_i=n_{b(y)}(X_i)$ use
$$
 \begin{aligned}
  U_j&=\sum_{\substack{i:j\in M_i\\\mathrm{entries}}}e^{n_i}c_i,\\
  D&=\sup_v\sum_{\substack{i:v\in X_i\\\mathrm{entries}}} e^{n_i/2}c_i .
 \end{aligned}                                                        \tag{1}
$$
Here $v$ is a fine site. The two arrays contribute additively.
We may take $D\le y^{-u}$ for any fixed $0<u<1/2$,
with the delay depending on $u$. A constant prefactor or
a fixed polynomial in $1+b$ can be allowed by reducing
$u$. Use the following statement for any prescribed fixed
output exponent $A>1$, taking $L$ sufficiently large first,
then $h$, the delay and the minimum side as in reset.

## 2. The output and the quantitative estimate

Use the **unmarked** scalar and kinetic adjustments, without
differentiating or retuning them. The exact output can be
written in the unmarked form with increments of the same
two kinds, and with the exponential of a further
field-independent marked scalar. Record its summands on
their original output supports before discarding the link
arguments. The scalar has only charge zero modulo four.
Every increment and scalar support contains the parent
sites of all its labels. In an output sum with a prime,
$n_i'=n_{b(x)}(X'_i)$ and $c_i'$ uses the output norms
and the **unchanged** radii. For the extracted scalar
use absolute value times its label radii. Then
$$
 \boxed{\displaystyle
 \sum_{\substack{i:j\in M'_i\\
        \mathrm{increments\ and\ extracted\ scalars}}}
       e^{A n'_i}c'_i
 \le \left\{C_A L^{-3}+\varepsilon_{L,h,u}(x)\right\}U_j,
             \qquad \lim_{x\to\infty}\varepsilon_{L,h,u}(x)=0 .}     \tag{2}
$$
$C_A$ is chosen before $L,h$. The bound does not count
the $L^4$ preimages of a parent. In (1) the sum involving
$j$ already includes the **whole** input with that label.
The field-independent scalar from a previous step factors
out by linearity and is kept separately, outside (2).

Apply the integrated expansion in
[integrand §3](overlap_occupied_integrand_dec24.md),
blob **2d7533f6e81eb64d8a9b608248764072445d4367**.
The label algebra commutes with each Wick operation,
likelihood, marginal, coverage test and integration.
A contraction pairs opposite charges, the comparison
operators preserve charge modulo four on each region,
and disjoint even products introduce no sign under
reordering. Every send or shared test merges the
participating supports. The labels stay on these
supports even if all their letters contract. This
proves the assertion on the parent sites through both
connected sums. At a regular coefficient on the output
the gauge symmetry is that of the whole tensor with
the output slots. Indeed the rooted gauge transformations
on the fine slice fix the coarse roots, and the inserted
tensors are invariant before passing to that slice.
Coarse transformations act simultaneously on the
roots and all incident indices. Integrating the site
frames conditionally commutes with this operation.
The mask operations below only use gauge-invariant
tests. Scalar gauge invariance on a short lift thus
holds term by term with tensor data grouped as above.
There is no need for translation covariance of the
marking pattern.

### Entries other than a single regular occurrence alone

We detail the extension of the absolute sums in
[regions §§2–4](overlap_occupied_regions_dec24.md),
blob **12b8fbc35cb90ba60fa0fa61975948fdc33c61af**,
and components §§3–5. In particular $D$ is allowed
to be larger than $g$. In a marked monomial the slots
within the first list of regions are still distinct
after exterior multiplication. The send bound (2)
therefore applies unchanged. The enlarged output cover
of an input of cover $n$, degree $d$ and attached
length $k$ costs at most
$$
                    C(1+n/L)+C d+Ck/b .                            \tag{3}
$$
This includes the prescribed parent anchor. With $L$
large the cost of all fixed output exponents times
$Cn/L$ uses less than $n/8$. The $d$ part costs a
constant per slot absorbed by the open and contracted
sums, and $Ck/b$ uses the spare connected length rate.
The number of sites or diameter of any input cover
costs a polynomial in $1+b$ and $1+n$. The number
of derivatives and the farthest-slot moment are
fixed. Changing the anchor for a merged term thus
costs at most a fixed polynomial in $1+b$ and in
the sum of its covers, degrees and attached lengths.
For instance changing an input direction bound from
one root to another a distance $d'$ away multiplies
each first direction by at most $(1+d')^2$. The
polynomial is absorbed by an extra output exponent,
the slot gain and spare length, with a remaining
factor $p$. This leaves a positive cover reserve
below $1/2$ on input. For a hit on a path use its
spare exponential summed back to a base site, and
for a hit on a fixed enlargement sum the base sites
within that enlargement. Summing parent preimages
here costs at most a fixed $L$-dependent constant.
Thus the undistinguished marked activities have
hit at most $pD$. For a distinguished occurrence
carrying $j$, take the full sum at (1) instead,
at most $pU_j$.

The relevant differentiated estimates of components
§4 use the norm of each incoming factor linearly.
The other inputs to them are the unmarked gauge
step, the common comparison, and the actual
thresholds. For an input with assigned flags
there is a compulsory seed, since every assigned
flag sees an incident nondefault plaquette.
Consequently the value norm suffices there, with
the prescribed hard arguments held fixed. This also
treats each companion, which sees a seed or a
tail event on its actual coordinate list. As in
components (3) and its tail grouping, one can
spend a factor $e^{c S_y^2}$ once per such
product or distinct tail representative for
small fixed $c>0$. No gain is needed per repetition
of a tail coordinate. An occurrence incident to
a seed keeps its own linear cost before this
summation. All assignments at the same seed
are summed with their original restrictions or
their positive majorants. These estimates permit
multiplication of all marked majorants by a common
factor as long as their increased hit is below
the small threshold of the tree sums.

Here is a counting justification of the dependence
on $U_j$. For unordered connected collections with
weights $a_i$, distinguish one vertex whose weights
are $a_i^*$. The exponential divisor for $k+1$
vertices becomes $1/k!$ on choosing that vertex.
If both weights carry a spare cover unit and the
corresponding undistinguished hit is $R$, the
absolute sum is bounded by
$$
       \left(\sum_{\substack{i\\\mathrm{distinguished}}}
                     e^{n_i}a_i^*\right)
          \sum_{\substack{k\ge0\\\mathrm{other\ vertices}}}
                             (4(2b+1)^4 R)^k .
$$
Indeed root a plane tree at the distinguished
vertex and pay the sites for each child at its
parent as in regions (5). A smaller fixed reserve
only changes the numerical constant. Apply this
estimate at the elementary component, at the
intersection logarithm and at the restoration of
the regular exclusions. At an intersection
logarithm use the Penrose tree bound of November
§12.2 first. If a selected output packing excludes
a regular marked cluster, that cluster attaches
to the selected support in the restoration.
There is exactly one distinguished input in a
nonzero monomial with $j$. All costs for finding
it are included by this rooting. The estimate
does not introduce either a volume sum or a
factorial in the number of prescribed tags.
After the fixed cover reserves, the unmarked small
vertices have hit at most $pg$, and tail and seed
gains can pay larger fixed powers than needed here.
Increase **all** small majorants by a common factor
$\epsilon_*/(g+D)$ with $\epsilon_*=
c[C_{L,h}(1+b+S_y)]^{-M}$ for sufficiently large
fixed $M$, as in components §5. Keep the linear
cost of the distinguished occurrence. Undoing
the increase for one additional vertex yields
a bound $p(g+D)U_j$ on the part with such an
attachment. An exceptional input alone still
has the compulsory gain just discussed. A
nonprincipal test of a marked regular factor
also has such a gain or a tail. The word kernels
at the fitted wave differ from zero-wave kernels
on a common disk by the estimate in
[wave §2](overlap_occupied_wave_dec24.md),
blob **98e52052436fd601bd05b5449c38bdfced0c89c0**:
for a marked singleton their change costs
$p|z|U_j$ by the same analytic kernel sums.
No derivative of a moving indicator enters.
This proves convergence with the claimed small
error outside the zero-wave principal singleton.

The unmarked normalizations of wave §3 and
reset §§2–3 use additive corrections, changes
of masks and forced attachments. Apply them to
the full exponential and packing without changing
the unmarked fitted numbers. The additive
unmarked terms cancel in the regular increment.
Their attachments to an increment have the
same estimate, using the flag gain for any
attachment forced by a mask. This includes a
flagged component whose assigned set comes
from an unmarked factor. The products in the
packing are reassembled with their actual
assigned sets and negative tests. Equivalently
one may first perform the operations as identities
in the commutative algebra, then take the
nonconstant part. All the unmarked label
choices made in the scalar and wave adjustments
can be kept in the zero-label coefficient.

### The principal occurrence

At zero wave this is exactly (2) of
[inherited](overlap_occupied_inherited_dec24.md),
blob **69098102f891afa35f8f070a4ebdbe44ab4218f6**,
at the single input with the specified labels.
For $d\ge2$ apply its §2 through (3), including
the six derivatives and two moments, **before**
counting any preimages of the parent. No short
moment cancellation was used in that part.
The leading factor at the prescribed exponent
is
$$
          C_A e^{C A n/L}(C_A L^{-3/2})^d .
$$
The contracted two-letter case permits $L^{-5}$
instead. The estimate is independent of whether
the two letters have opposite charge, with a
forbidden contraction absent. The other costs
there are at most $C_{L,h}(1+b)^C t$ after using
the spare cover, degree and length weights.
Thus the sum at one specified label costs
$(C'_A L^{-3}+o(1))U_j$. If $d=0$ and $n\ge m_L$,
the same argument without the slot gain uses
$e^{-c m_L}\le C L^{-3}$ from the old cover.
No lift on this last support is needed.

For a short scalar use November (13.6)–(13.11).
Here are the changes to (13.12)–(13.13).
The directions have exponent two and the old
function is gauge invariant with zero value
at identity. On the common lifted patch its
gradient there is zero, since the adjoint
representation has no invariant linear function.
Its Hessian kills a lattice gradient against
any other direction, by differentiating gauge
invariance and using the zero first variation.
In particular this holds for every field
constant by link type on the patch, by using
a site-linear gauge there. The ancillaries of
(13.7)–(13.9) apply to a single such scalar.
The deterministic response $T$ from coarse
directions to the old normalized directions
has norm at most $C/L$, and after subtracting
its constant part at most $C/L^2$. These
are (13.10)–(13.11) with $P=2$, also for
the field itself in the coarse axial gauge.

For orders zero through two replace the
argument by the deterministic response and
first derivatives by the corresponding
responses. The integrated error is at most
$$
              C_L(1+b)^C(t+S_y^{-1})c_i.
$$
Indeed use the two good-domain interpolations
of (13.7)–(13.9) from the noise to zero and
to the deterministic response. A noise
increment or its first two normalized
derivatives costs $g/t$ times a Gaussian
polynomial, higher sensitivities of the
coarse chart have the factor $t$ up to
fixed polynomials, and a differentiated
density has the same $t$ gain. The profile
deficit in the constant integral is
$C_L(1+b)^C e^{-c_L S_y^2}$. Taylor's
formula for the deterministic expression
now gives $C L^{-3}c_i$ on these orders.
Its degree-two part actually costs $C L^{-4}c_i$,
since each argument can have its constant
part removed. The remainder has three
responses including any differentiated
arguments. For orders three through six
use the first sensitivities on the actual
integrand as in the high-order argument
following (13.9). Three such sensitivities
already cost $C L^{-3}$ up to the errors
above. Higher sensitivities and density
derivatives have the small error directly.
This avoids both a seventh derivative and
an assumption on the affine-pair Hessian.
The output support of a short scalar has
bounded cover by (3), with constant fixed
before $L$. The sum of these estimates uses
the given old coefficients at $j$, without
a further count of their sites.

### Extraction

On each short output scalar term $f$ with
good indicator $\chi$, put $c=f(1)$ and use
$$
                 \chi f=c+\chi(f-c)-(1-\chi)c .
$$
Record $c$ in the marked scalar exponent.
Every term here has the same labels and
charge zero. The regular and recorded costs
increase by at most a fixed factor. Restore
the last term in the exceptional packing
using the last tree estimate above. It
touches a flag and its hit is at most
$pD$ with the available spare exponents,
by the hit version of the same estimates
with no distinguished input. A hit of
one of the new terms carrying $j$ still
has the extra flag gain in the packing.
Keep the masks on all long terms. This
proves (2) with the asserted short scalar
condition at the next level. The estimate
controls **increments** of a density,
without dividing by any conditional
component of that density.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
