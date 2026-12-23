# Ordered higher action derivatives in the overlap law

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap E08 at E07, E15 and E16.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the physical sequence and inputs](overlap_repeated_target_dec23.md).

## 1. Higher derivatives of the physical action

Take the commuting spinor profiles of
[the two variations](overlap_repeated_hessian_dec23.md),
now arbitrary on fixed compact supports with thermal
continuation. Use all components. For an ordered list $I$
of $p$ labels $i_1,\ldots,i_p$ let
$$
               A_I=q_{i_p}\cdots q_{i_1}S,\qquad
               q_i=a^{-1/2}Q_{\xi_i}.
$$
Here $S$ is the complete action and the rightmost variation
acts first. The index $i$ labels an independent profile.
The action is varied by [overlap (11)–(20)](ward20_current_and_defect.md).
For $p=1$ use the original summation by parts
$$
        A_{(i)}= B[\xi_i^TC]
                  -S_\mu[(\partial^{c\mu}\xi_i/a)^TC] .            \tag{1}
$$
On the right $S_\mu$ denotes the supercurrent, and the
brackets include exactly the respective site factors
$a^{-1/2}/g$ and $a^{1/2}/g$. The difference is on the
test in the extra argument with the other arguments fixed.
Each factor in a product of these terms is prescribed by
[the field and mixed pair operations](overlap_repeated_prescription_dec23.md)
after (1). Use multilinearity with all signs.

For $p\ge2$ expand the actual differentiated action instead.
Each profile now has a site label, with no finite difference
on the profile in this expression. Each derivation on a link
marks that bond and inserts one gluino at one of its ends.
It differentiates inverse products with the original inverse
rule. On a gluino it replaces that slot by
$+(2/g)\gamma(F)\xi_i$ at the same site. Further variations apply with
their exterior signs to all these coefficients and slots,
including the rotations of the initial bond changes.
The starting action has at most two gluinos. A term of
$A_I$ has at most $p+2$ slots and parity $p$ modulo two.
There is one weight $a^{-p/2}$ and at most powers of $\beta$
elsewhere. There is **no** product of independent action
sums within this one ordered derivative. Every derivative
acts on one term of the preceding expression.

Every derivative of a gauge summand is on one face,
including the derivatives of its original convolution.
When a term still contains a logarithmic derivative, use
the uniform moment bounds of [the collar estimate (7)](overlap_exponential_collar_dec23.md)
at every fixed order, including products by Hölder.
Terms differentiated through zero density are legitimate:
the gauge density is flat at its support boundary, while
any fixed collection of log derivatives grows there at
most polynomially in the inverse face margins, by §4 of
that reference. At each cutoff the product with the
density and any finite derivative of that product therefore
extends by zero. No value of a singular logarithm is used
as a standalone observable on the zero set.

For the fermion action expand its exact kernel into its
first $\lceil\beta^2\rceil$ polarity terms (including the
independent constant) and the remaining tail, retaining
both in the original expression. Vary every forward and
backward occurrence, the two gluinos and the generated
coefficients. For the finite part a differentiated path
has length at most $2\lceil\beta^2\rceil+1$. Each earlier
tangent uses only bond endpoints or grows by a fixed
number of steps at the next variation. Hence relative
to a first profile location the other profiles, gluino
slots and used links are within $C_p(1+\beta^2)$.
At specified indices use the **matrix** bounds of
[segments §1](overlap_edge_segments_dec23.md) on each
ordered derivative of the kernel. There are only powers
of $\beta$ in the sums at fixed anchor, without a sum
of absolute values over all polynomial paths. The tail
and each fixed derivative thereof at fixed marks cost
at most $C_p e^{-c\beta^2}$ by that same section.
The unrestricted number of placements before truncating
costs a fixed power of $N$ at each fixed total order.
These errors remain negligible even with the $1/m$
bound on the remaining inverse, the original site weights
and the force moments just stated.

## 2. A local expansion in the profile arguments

We give an expansion with explicit Taylor terms. Removing
them below is a way of estimating the remainder. They are
kept in the finite Ward identities and are not identified
with a physically normalized stress or translation contact.

For a block $A_I$ with $p\ge2$, let $\bar X$ be the mean
of its $p$ physical profile arguments and write the arguments
as $\bar X+(X_j-\bar X)$. Apply
$$
            1-T_{4+\lfloor p/2\rfloor}                             \tag{2}
$$
on this block alone, by scaling every displacement from
$\bar X$ by the same parameter, with the Taylor polynomial
taken at zero and evaluated at one. Do this for every
such block. In field pair operations use $\bar X$ as the
vertex argument, translating all its profile coordinates
together and leaving the differences from $\bar X$ fixed.
These Taylor operations commute with (2) because they act
in the mean and relative coordinates separately. Positions
and link coefficients still use the unaltered fine sites.

Use all pairs in [prescription §§1–3](overlap_repeated_prescription_dec23.md),
with the following extension for each new block of length
$p\ge2$.

* Treat the whole block as one field vertex. Permit each
  intervertex field pair involving a gluino of this block.
  Never select its internal pairs. They will be integrated
  in the residual word. No mixed subtraction in (4) there
  uses a block of length at least two. Equations may pair
  to it normally in the exact integral, with no marks from
  those particular hits.
* In counting $t$ include each such vertex once. In the
  numerator of the degree count of prescription (1), in
  addition to $3e+2z+3h'$ for the other types, add
  $4+\lceil p/2\rceil$ for each such vertex in the component.
  Here $e$ already counts **all** intervertex edges.
  Use that same degree rule, and use the two subset sums
  (2) and (4) there. The mean and the independent positions
  at the other vertices are the arguments of the component
  operation.

In the expansion of §1 apply the new operations only
to the finite part of each higher block. Keep each tail
term as an uncorrected factor, except for the operations
on the other labels. Thus every term without new operations
on a given block uses its full original value on summing
the finite and tail choices. All new corrections involving
it are local at the range in §1. In estimating (3) the
terms with any tail are negligible by §1 and can be
discarded after the equation identity. The physical
denominator has not been expanded.

The total difference between the original product
(with only the initial spectator prescription) and this
expression is explicit. On the original list first expand
the new pair operations by their two subset sums, subtracting
the old spectator-only operation. In addition expand the
product of (2), keeping the terms with at least one Taylor
polynomial and their actual inclusion and exclusion signs.
Equivalently take the literal difference of the two finite
expressions, subtracting each extra operation once. When
there are new field pairs there may be jets involving their
endpoints. No jet involving a remaining higher block changes
its relative coordinates except (2). There is a finite
local expansion for every fixed number of derivatives, with
no adjustment made after evaluating a test or a gauge integral.
In particular the terms on a common second derivative in
(2) include both orders of the action response measured
[at (1)](overlap_repeated_hessian_dec23.md).

## 3. Remainder estimate on arbitrary products

Let $n$ be the total number of profile labels, $d'$ the
total number of original spectator and profile positions,
and $Q$ the number of spectator gluino slots before matching,
excluding equations. Use
$$
                          M=64(d'+Q+n+1).
$$
For arbitrary fixed products as above with **at least one**
block of length at least two the prescribed remainder
satisfies
$$
                    |H|\le
                  C a\beta^D \|h\|_\infty\|\Phi\|_{C^M}.                \tag{3}
$$
Here $\Phi$ contains the independent test arguments of
the spectators and all profiles. Use the stated convention
for first differences in (1), acting before taking any
restriction of the test. Every contact term in the expansion
is evaluated in the same law. The constants are uniform on
the declared mass domain and test box at fixed orders.

To prove (3), use the exact equation identities first,
and then the same coefficient replacements as in
[the proof of the repeated estimate §2](overlap_repeated_bound_dec23.md).
For the new blocks the locality bounds of §1 allow these
estimates with the additional fixed powers of $N$ from
all sums and weights. Complete the two subset cancellations
of prescription (5). The relative jets (2) are fixed for
every choice of partial pairing. A mixed assignment to a
higher block is supplied only by a residual equation, and
is ignored in taking subsets for (4) of the prescription.
Thus every full assignment still has its original sign.

Fix all monomials and the injections of the ordered
equation labels into the ordered gluino slots. Every
injection is allowed that respects the contact deltas,
including assignments to gluinos created by differentiating
a link, assignments to either endpoint of a differentiated
kinetic kernel and to the remaining slot of a shifted
bilinear. The $q$ equations assigned to a higher block
identify their sites with their selected slots. They have
no additional independent sums after those slots have
been located. At a block with $v$ displayed slots each
assignment and remaining pairing falls into exactly one
of the cases
$$
             v=q+l+2i,\qquad q,l,i\ge0,\qquad v\le p+2 ,
$$
where $i$ counts within-block contractions. Each of
these last $i$ pairs is left intact and bounded with
the residual contraction estimates. The parity of $v$
is the parity of $p$. The number of choices for the
injection and pairing is bounded in terms of $k,Q,n$
alone. A curvature produced in a gluino shift, even one
of several in the same monomial, is part of the block's
local link coefficient. It has neither an independent
site sum nor a free corner transport. Its $1/g$ factor
costs a power of $\beta$. At an uncontracted force use
the same coefficient bounds as in §1. None of these
internal curvatures is a moving clover of the placement
count.

For a vertex of length $p\ge2$, with $q$ assigned equations
and $l$ slots matched to other vertices, its exponent is
$-p/2+3q/2$. Relative to $4-3l/2$ the possible loss is
$$
                  4+p/2-3(q+l)/2\ \le\ 4+\lceil p/2\rceil.
$$
This includes every remaining internal pair.

For a connected field component choose one first position
at cost $C a^{-4}$. Each of its higher blocks has all
profile sites and all additional kernel and gluino sites
within polynomially many fine steps of its first position.
Follow the other vertices on a spanning tree of actual
field pairs. Every such pair has polynomial range, so
the count beyond this first choice is polynomial in
$\beta$. The sum of the external slot counts $l$ is
twice the number of intervertex edges. Thus for higher
blocks of lengths $p_i$ in this component, and actual
decorations $z'$ of the ordinary singlets, the exponent
before any Taylor operation is bounded below by
$$
     4(t-1)-3e-2z'-3h'
         -\sum_{i\ {\rm higher\ blocks}}(4+\lceil p_i/2\rceil).
$$
The integer on the right is the negative of the modified
$j$ plus $2(z-z')$. At $j\ge-1$ the field remainder
gains $j+2$, and at $j<-1$ the displayed exponent alone
is sufficient. This proves the two-power gain also for
a component connecting two different higher blocks
through several slots at one spectator.

Fix these positions first. On an isolated higher block
the free anchor costs $Ca^{-4}$, the other positions
only powers of $\beta$, and (2) supplies
$5+\lfloor p/2\rfloor$ powers of $a$. The net exponent
is at least
$$
              1+\lfloor p/2\rfloor-p/2+3q/2 .
$$
For even $p$ this is at least one, and for odd $p$
the isolated block necessarily has $q\ge1$ by parity.
All equation paths there are fixed sinks. The other
one-hit, three-hit and clover positions obey exactly the
integrated count in §§2–3 of the repeated estimate, with
these fixed paths added. Indeed all paths assigned to higher
blocks now have fixed endpoints, even if several endpoints
coincide. Any moving group near a fixed endpoint is attached
and costs at least one power. Every unattached group must have
two or more members. An unattached pure clover pair has
zero exponent, larger pure clover groups gain powers, and
any group with a one-hit mark gains at least one power by
the proximity jet or its raw count. No such jet can depend
on a higher-block profile argument. There is no need to invoke
an asymptotic value in a surviving clover pair or triple
here. Every term has gained a power from a higher block.

For the derivative count the number of additional gluino
slots in all blocks is at most $3n$. The sum of the extra
degree allowances in §2 is at most $5n$ and that of the
orders of relative remainders at most $6n$. The total
order of all first differences in (1) is at most $n$.
Together with the counts in the repeated estimate these
fit within $M$. This proves (3) for general joint tests.
No condition of disjoint external supports has been used.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
