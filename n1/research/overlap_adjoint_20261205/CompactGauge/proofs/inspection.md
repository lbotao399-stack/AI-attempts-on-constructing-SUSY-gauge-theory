# Absolute estimates for several observations of the same history

## Inspections at many levels

Fix the period, the return data and a sufficiently high **fixed**
observation level $s_0$. Keep all exterior coordinates there
and the history through zero. Use [the common vacuum division](vacuum.md)
on the reference and retain the [sector weights](sectors.md).
Throughout this comparison write $a=a_N$, $M=H_N$, $y=x_N$
on one simple copy. For comparisons involving several use
one of their $y$'s for polynomial sizes, and the actual $x_s$
in every step. Set $r$ equal to the first index with
$H_r\ge\exp(y^\tau)$ for fixed $0<\tau<1$. For $r\le l<N$
inspect the union $D_l$ of boundedly many deterministic
balls of polynomial radius in $y$ in level units, with
$F_l$ indicating any actual flag there. Prescribe failure
on levels $\mathcal R$. Put
$$
 \mathcal S=\sum_{\substack{l\in\mathcal R\\\mathrm{inspections}}}
                           S_{x_l}^{3/2}.
$$
For several copies one may use the minimum at each level,
summing the choices of supplying copy. By $x_l\ge c y^\tau$
and [the delays](step.md), any fixed $A,B$ satisfy eventually
$$
 y^A(C'_j)^B e^{-c'_j S_{x_l}^2}\le e^{-5 S_{x_l}^{3/2}},
 \qquad L_{l+1}^A\le e^{S_{x_l}^{3/2}/2}.                          \tag{1}
$$
This applies also to the smaller seeded rates of that step.
Retain every earlier failure when refining the tests.

Here are the signed bounds in the total sum over roots
with six derivatives, two moments and spare cover, using
[the multilevel idea](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/inspection.md).
For each assigned flag set $B$ in the packing multiply
its entry by $1-z_l1_{B\cap D_l\ne\varnothing}$ with
$z_l^2=z_l$. Their product is exactly $1-z_lF_l$ by
the partition of the actual flags. Evaluate at one for
success and take minus the linear coefficient for failure.
The sum of absolute coefficients at any radius at least
one is submultiplicative. The constant term remains
the unmarked fit.

With incoming total $U$ excluding previous numbers, adding
this mark at radius one costs at most
$U'=2U+e^{-4 S_{x_l}^{3/2}}$. Indeed the unmarked attachments
are paid by their seeded hit at a site of $D_l$, using
(1). Without inspection use $U'=U$. For singlet entries
after scalar extraction and $U'\le x_l^{-1/4}$, one
step costs at most $U'/16$ including that step's numbers.
The linear estimate without a new child count is
$C_j L_l^{-3}$ by [the transport bound](columns.md):
an odd singlet begins at $7/2$, a nonconstant even one
at three, and the lower norm uses only these orders.
The nonlinear cost is at most
$U'\sum_{\substack{k\ge1\\\mathrm{additional\ marks}}}
(p_{l-1}U')^k$ by [the anchored estimate](collisions.md)
with total sums at all further hits. For a difference
pay the $k+1$ choices in a larger polynomial. Take both
costs below $1/64$ times $U'$ at late indices.

Every term with the new $z_l$ has a packing entry with
a compulsory failed site. Apply the seeded estimate on
its **joint** component before forgetting assignments,
retaining a fraction of the exponential in both the
intersection sum and its restoration. Root once at that
entry and, for a difference, distinguish one further
occurrence by the preceding geometric bound. This gives
$U'e^{-3 S_{x_l}^{3/2}}$ on this part including its numbers.
One can therefore increase that radius after the step to
$e^{2 S_{x_l}^{3/2}}$, with contraction at least a factor
four on $U$ plus the new unmarked inspection cost.
A fixed number of extra inputs of size at most $y^{-5}$
at arbitrary levels above $r$, with initial total at most
$y^{-3}$, fit these bounds. Below $r$ continue the same
contraction to $s_0$ without new flags. Sum numbers
geometrically and use the finite evaluation at $s_0$.
Undoing the radii gives $C_{s_0,D_0}e^{-2\mathcal S}$ in
signed variation, and an extra $C\epsilon$ for an initial
difference of norm $\epsilon$. A bounded number of
predicates at one level may be combined by the identity
$1_{\text{no flag in }D}=\prod_{v\in D}(1-1_{\text{flag at }v})$.
For absolute bounds require just one of the forced failures
per level. For signed deletions one can use separate
idempotents at radius one, losing at most $e^{CN}$.

## Returning to individual histories

Take a fixed number of ordered blocks of centered
coordinates on levels $l\ge r$, with $k$ slots in a
connected cover of $n$ balls of radius $b_l$ on that
level. Both $k,n$ may be polynomial in $y$. Include
also a fixed number of individual fine letters. Omit
the bounded number of levels of these blocks in
$\mathcal S$. For any required fixed or pre-ratio
constant $D>1$ chosen before enlarging the late ratios,
the integral of the output norm **before** averaging
the histories is bounded by
$$
 C y^C e^{-2\mathcal S}
     \prod_{\substack{l,n,k\\\mathrm{blocks}}}
                    e^{C_0 n}(h_l/D)^k .                           \tag{2}
$$
The constant in the cover can be chosen with the
fixed output reserve for the final transfer of each
block, increasing that reserve before choosing ratios.

Pull back the rows with the actual columns to the
fine end. Apply the two complementary line tests in
[the positive identity](variation.md) with *all*
output lines in each factor. In each complete
factor sum the paired rows over the colors of their
simple copy with fixed chirality and the prescribed
sign. Positivity gives domination at each history.
There are at most $d$ distinct such pairs on a given
site and chirality in one raw list of $d$ colors.
Use all the pairs from one block in this factor
as a **single** even mark at its level. It can
emit a number. In particular the estimate does
not require a nonzero residue of any number of pairs.
The same representation is valid for a block
introduced later, by composition of the actual
exterior pullbacks.

For $k'$ raw slots in a doubled block its first
transfer has bound
$$
       p_{l-1} e^{C_0 n} (h_l/(4D))^{k'}.                          \tag{3}
$$
Indeed repetitions vanish on the raw list before
taking the majorant. A send identifies its coordinate
and target list. At receiving weight $\sqrt{b_R}/h_l$
the sum of open, sending and receiving costs relative
to $h_l$ is at most $C_j R^{-3/2}+2\sqrt{b_R}/h_l$,
$R=L_l$, by [the substitution](frame.md) and
[the contraction choice](step.md). Pay $d^{k'/2}$ for
the color sums. Length $u$ in attached walks costs
$C_j(1+n/R+k'+u/b_{l-1})$ cover units at output.
Pay these by the step polynomial, $e^n$, a fixed
per-slot increase and the path reserve, respectively.
On the real marginal the six derivatives and two
moments add fixed powers of the degree, cover size
and scale factors. Absorb these by an additional
cover exponent, a per-slot increase and the polynomial.
At most six slots lose their small estimate, costing
a step constant. Choose $R$ after the pre-ratio costs
and then $h_l$ as in the step. This gives (3), also
for simultaneous blocks by the two anchored sums
using the other total costs at hits. A cover joining
different blocks is never charged to an input.

Use radius $y^{-C}$ divided by (3) on this block and
similarly on the individual coordinates. Undo these
radii after the singlet calculation above. The two
doubled degrees sum to $2k$, and there are at most
$2^k$ choices after Schwarz, proving (2). All new
positive factors in this use of the identity are
against the original gauge weight. Winding losses in
the unmarked scalar use [the sector sum](sectors.md),
without a lower bound on any individual return.

## Projected actions and adjoints

Use (2) for the projected generators in [the occupied
comparison](frame.md), with $D=2$ at the end. Also
allow $j'$ prescribed microscopic adjoints at the
far left in reversed order, giving an extra
$C_\epsilon M^{(-5/2+\epsilon)j'}$ for fixed $j'$.
For actions at different levels require that finer
groups project to distance larger than a sufficiently
large fixed polynomial in $y$ from the coarser ones.
Include the assigned fine letters in the groups.
At equal levels no separation is needed for (2).
Assigned far-left adjoints must remain to the left
of all fine letters. They represent right multiplication
on the output, including the parity in [the missing line](incident.md).

Use the numerical path majorants for the projections
in [the common history](history.md). The free symbol
has an exponential Fourier sum. After transporting
paths, comparison in a product by exchanging steps
costs $C(1+u)^2$ times the cap at length $u$. The
square correction thus has norm below $1/2$ at a
smaller rate by the cap choice. The binomial series
gives a pre-ratio bound per letter also on summing
path suprema, with additional cover $C(1+u/b_l)$.
Choose the initial $D$ in (2) to absorb these costs,
and take $h_l\ge4D$ at late levels. In centered
coordinates use the canonical anticommutators.
Alternating triples of the same coordinate reduce
by $X X^\dagger X=X$ and its adjoint. Equal successive
letters vanish. Moving remaining adjoints left gives
at most two terms per coordinate, a deleted pair
saving both slot prices. Across distinct levels a
finer adjoint has no short contraction into a coarser
action: the composed column moves at most $C J_N$
in the latter units, besides the projected supports
already included. Carry the remaining adjoints to
the bra. Each acts by a wedge of its column. At a
fine input this costs at most
$$
 C_\epsilon\prod_{l=s_0+1}^N
                  L_l^{-5/2}e^{|z_{l-1}^{\rm wave}|/2}
          \le C'_\epsilon M^{-5/2+\epsilon}
$$
by [the column estimate](bonds.md) and the delayed
wave bound. Other wedges cost at most one.
For total degree $\le C y^B$ first cut displacements
at $y^{B'}$, $B'>B+4$, and then choose the separation
polynomial. The larger displacements have price
$\exp(-c y^{B'}/b_N)$, paying even for
$\exp(Cy^B\log(2+y))$ contractions, loss of the
fixed adjoint powers and $\exp(C y S_y^{3/2})$
for dropping inspections. This proves the claim.
Bounded Borel arguments with total outcome modulus
at most one can now be suppressed on the original
histories.
