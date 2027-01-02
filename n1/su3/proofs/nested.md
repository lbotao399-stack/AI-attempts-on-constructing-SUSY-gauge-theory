# Reduction order and the graded bracket on overlapping supports

OpenAI Codex, 2027-01-01. Use
[the weighted normal directions §§1–4](../../research/overlap_adjoint_20261205/overlap_full_action_orders_dec26.md)
and [the enclosure calculation §§1–4](../../research/overlap_adjoint_20261205/overlap_full_action_ward_dec26.md)
with [contacts](contacts.md) and [exterior](exterior.md).
We work in the four-space state of selection at $m=0$
with the full polynomial products. Allow the exterior
of contacts §1 with positive distance to all active
regions, including each enclosing profile.

## 1. Composition

Choose nested complements $U$ in the centered enlarged
label spaces. The intersection of the larger null plane
with any embedded lower space is the embedded null
plane by the identical separated tests. Extend a
splitting one weight at a time, averaging under the
finite symmetries with their conjugations while fixing
the earlier splitting. For a representative always
use its actual original columns in products. Profile
derivatives are taken on those positions before all
restrictions.

Give each position positive multiplicity $m_i$, initially
one, and every collapsed set $A$ multiplicity
$m_A=\sum_{i\in A}m_i$. On each axis use
\[
        D_A=\sum_{i\in A}\partial_i,\qquad
        d_i^A=\partial_i-(m_i/m_A)D_A.
\]
The $d$ are normal to the diagonal in the sense that
they hold the weighted common point fixed. Their sum
is zero. Deleting one gives a basis of this kernel.
Use contacts in these coordinates. This changes only
the split of the derivatives on the diagonal lift
in many (3). It preserves total degree, powers of
$a_N$ and costs in $\rho_s$, with fixed matrix constants.
Use dual normal monomials to detect the coefficients.
No weighted point is rounded on the lattice. The
directions for nested sets satisfy
\[
 D_B-(m_B/m_A)D_A=\sum_{i\in B}d_i^A,\qquad
 d_i^B=d_i^A-(m_i/m_B)\sum_{j\in B}d_j^A .                          \tag{1}
\]
Thus compositions remain normal, adding orders.
Derivatives within the output label remain on
that label.

For every ordered list $F_I$ there are local maps $U_A$
giving
\[
 T(F_I)=\sum_{\pi}\epsilon_\pi\,
                    T\left(\prod_{A\in\pi} U_A(F_A)\right).         \tag{2}
\]
Equality of insertions means equality after testing
on joint profiles and beside the stated exterior.
The sum is over partitions ordered by least member,
using the graded shuffle. Each map returns a centered
representative in $U$ or an integrated number, with
output top plus normal order at most $w_A$. Singletons
project along the null space and keep identities.
Nonsingletons vanish on all-representative lists
and whenever any input is numerical.

To prove this, first split each input and order the
original null positions by arbitrary priority. Apply
contacts (1) to the first surviving null in this order.
The result is a sum with fewer nulls. The targets can
include any previously merged field. Integrated numbers
leave the list. Smoothness and the exterior margin
persist after differentiation, restriction and integration.
By (1) and $4+\sum_B(w_B-4)=w_{\cup B}$ for disjoint
blocks, the stated degree bound persists. For a fixed
final partition, the paths of reductions within its
blocks determine the full path uniquely. At each step
perform the prescribed local step in the block of the
first surviving null. Hence the coefficients factor,
without an interleaving factorial. A block moves with
the sum of its member parities, giving exactly the
shuffle in (2). Define $U_A$ by the paths ending in
one output on $A$.

For two priorities subtract the results. By induction
all terms on proper partitions agree. The remaining
one-block difference vanishes by the detecting tests
of contacts §2, which still work under centering by
triangular change with the scalar columns. This proves
uniqueness including every number, hence graded
permutation covariance. The same argument applies
when a bound on an input top is enlarged with its
actual prescription unchanged.

For instance for two null inputs $n_1,n_2$ and the
remaining representatives $F_I$, let $C(n;F)$ mean
the full merger of contacts (2) with first equation
$n$. Put $L_{12}=C(n_1;n_2,F_I)$ and
\[
 H_{12}=\sum_{\varnothing\ne B\subset I}
     \epsilon_B C(n_1;C(n_2;F_B),F_{I\setminus B}).
\]
Use zero for an inner number. The two orders give
$L_{12}-H_{12}=(-1)^{p_1p_2}(L_{21}-H_{21})$.
Indeed when the first equation hits $B$ alone, moving
the second through $B$ and then the merged output
costs $(-1)^{p_2 p_B+p_2(p_1+p_B)}$. If both equations
merge at once no remaining merge can occur. This
retains contacts in which an equation itself is hit.

## 2. Plateau actions

For $X=Q_\alpha,\bar Q_a,p_\nu$ write $s_X=1/2,1/2,1$
respectively. On $E=T(F_I)(\Phi)$ there are unique
rules
\[
 XE=\sum_{\varnothing\ne A\subset I}
   \epsilon_A T(R_X(F_A),F_{I\setminus A})(\Phi),\qquad
                  \deg R_X(F_A)\le w_A+s_X.                        \tag{3}
\]
Use the null current on the derivative of a test $f$
as position 0 of top $4+s_X$. In contacts take the
normal variables within $A$ as in §1 and also $x_0-y$
where $y$ is the weighted common point of $A$.
The extra normal derivative is $\partial_0$ and
the common one is $\partial_0+D_A$. Thus the same
change-of-coordinates proof applies. Keep order zero
in the extra variable, since $f=1$ around all of $E$.
On the left the derivative of $f$ is disjoint from
the enclosed positions. For local divergence tests
without a plateau one retains every normal order.
Uniqueness in (3) follows by increasing the list size
and using contacts §2 on the last full merger. Testing
with separated polynomial exteriors suffices for
coefficient equality beside all the allowed exteriors.

In particular, with $D_{I,\nu}$ differentiating the test
in common translation,
\[
                          p_\nu E=-T(F_I)(D_{I,\nu}\Phi).           \tag{4}
\]
First test with a separated polynomial exterior $W$.
Split the exterior shell of (3) in exterior into two
plateaux. The translation action on $W$ is the negative
test derivative by exterior §3. Moving this derivative
back by translation invariance of jetlimits §5 proves
(4) on these tests. The common test derivative has a
rule of form (3). For each $i$ split the label carrying
one extra test derivative in $U$ and a centered null
at top $\Delta_i+1$. Keep the representative as the
singleton term. Apply contacts (1) to the null with
every other position untouched, summing on $i$ with
the internal sign of moving $i$ first in its incident
set. This has degree at most $w_A+1$ and numerical
inputs give zero after integration. Thus uniqueness
extends (4) coefficientwise without differentiating
any exterior observation.

## 3. Two orders of odd shells

With $t^\nu$ as in low §2,
\[
 \{Q_\alpha,\bar Q_a\}E=t^\nu_{\alpha a}p_\nu E,\qquad
     \{Q_\alpha,Q_\beta\}E=\{\bar Q_a,\bar Q_b\}E=0 .                 \tag{5}
\]
Take three nested plateaux $f_2,f,f_1$ from inside
out. The difference $f_1-f_2$ acts only on the
current on the derivative of $f$. Exchanging two
odd currents reverses the sign of the inner term,
giving the sum of the two orders with no passage
through $E$. The action on the middle current with
this exterior is the one of tensor (1),(4),(5)
by exterior §3. For the mixed bracket the improvements
are $C^1/2+C^3/4$ or $-C^1/2+C^3/4$ according to
order. Both integrate to zero against a gradient.
For equal chirality the derivative of the charged
scalar in tensor (5) gives zero by the symmetric
Hessian contraction, equivalently the single-current
identity of low §3. This proves (5) using (4). A
translation applied to the middle current gives
its translated derivative, which integrates to
zero since $\partial_\nu f$ vanishes around every
other insertion. Thus translations commute with
both actions.

For clarity, collapsing first $B$ inside $A$ in
$XY$ gives the one-block coefficient
\[
     K_{XY}(F_A)=\sum_{\varnothing\ne B\subset A}
         \epsilon(B,A\setminus B)
         R_X(R_Y(F_B),F_{A\setminus B}).
\]
Use (1), and zero for a numerical inner output.
The top plus normal order is at most $w_A+1$.
In the anticommutator the two disjoint hits on
$B,C$ cancel. Relative to final order $C,B$ and
the original shuffle, with original parities $b,c$,
their exponents are $bc+c(b+1)$ and
$b(c+1)+(b+1)(c+1)$ respectively. These differ by
one even when an output is numerical. Uniqueness
in (3) therefore gives $K_{XY}+K_{YX}=0$ for equal
chirality and $t^\nu_{\alpha a} R_{p_\nu}$ otherwise.
This is the plateau identity on every diagonal.
It is distinct from the local two-equation identity
of §1 with independently varying profiles.
