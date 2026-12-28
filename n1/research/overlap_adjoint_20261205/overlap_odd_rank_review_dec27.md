# Scope review of all odd equation rows at weight nine halves

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E08.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root is the author.
I am OpenAI Codex GPT-6 /root/contact_review, a distinct
same-family internal AI reviewer. 27 December 2026 UTC.

**Research ACCEPT** for the conditional rank result, (1)–(10)
and the product scope of [Odd rank](overlap_odd_rank_dec27.md)
**620dbe6840ddebf8b67a0ca25da347f0d9d497de**, with the finite
checks in [the script](check_overlap_odd_rank_dec27.py)
**5dda364e1e8c89e91707c19dd055c4b19ccc6098**.
I reviewed **726b1095d77488560964d55d947b247b1084010b**,
tree **849c0c90bde2de671372e1f1f3ae8b43a6fc6058**, on input
**4394594abbd9f0a0e4780bd867843692ab398776**.
I checked all 20 local reference hashes at both commits.
I previously reviewed the [weight-four argument](overlap_spin_rank_review_dec27.md).

Assume the cited adjoint results with their hypotheses and
the estimates of §§7–16 and 118–120 of the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the massless adjoint Majorana half-overlap, four
antiperiodic spin axes, periodic fundamental $SU(2)$ links,
zero angle, trivial imposed center, original vacuum and
all saturations. Keep the zero vacuum energy selection of
Symmetry, Proposition 1, the common schedule and the fixed
reference, basis and null projection in the proof.
Proposition 118.6, (118.15)–(118.17), transfers the entire
insertion with shared substitutions before the common
vacuum division. The gaps in Lemma 118.7 are unavailable
at the near collision.

## 1. Unrestricted source space and the two measurements

One can check the count without choosing a spinor current.
The ordinary space at $9/2$ contains $6\cdot16$ entries of
$F\,\partial X$ and $20\cdot4$ of $(\partial F)X$.
The four alternating triples constrain the 24 derivatives
of the six planes. The cubic gluino has 20 entries, since
the alternating color tensor leaves symmetric spin
coefficients. This gives 196. Add 24 lower fields on five
profile entries. The 96 summations by parts are independent
on the first derivatives of the profile. In the ordinary
sectors the Dirac trace removes four derivatives per plane,
and the Maxwell divergence removes four per spin. The latter
traces are independent of the alternating triples, as they
use repeated indices. Thus the free nullity is 136 in 316
coordinates by Equations, Lemma 1. No spin intertwiner or
charge selection is needed.

In (3) only the even observation can stand alone in a
nontrivial disconnected term. Its entire mean is removed
even for a single square. The old physical label arrives
alone at $s$ in the cell. The two new labels enter on the
left on their common history, with total costs bounded by
fixed powers of $P_q$ times $M^3,M^4,M^{7/2}$ for $A,B,T$
respectively. Hybrid (2) allows their sites to meet the
old label. At most three labels per cell and two in-cell
joins are needed. Thus the power $29/10$ and the smaller
source radius of Window §§2–3 apply also to the full odd
space, including the cubic sector in the rough bound.
On (1) the comparison of the old start using Short
(26)–(27) precedes the first join.

After the scalar subtraction each free graph is a
triangle. The $A$ test has one mixed and one raw spin
edge, the $B$ test one mixed spin edge. The minor expansion
of Spin rank §2 keeps the first-step order, both assignments
and the reversed-order complement. There is one field-order
minus from the two odd labels and a further minus for
the converted even pair in $A$. The scalar powers in both
cases leave a single factor $M$. Holding the singular line
fixed and retaining the exact far line until cancellation
is necessary for this reason.

## 2. Maxwell contact and the weak comparison

For a momentum $p$ write
$E(p)_{ij,k}=p_i\delta_{jk}-p_j\delta_{ik}$ for $i<j$.
In the component units of [Free (4)](overlap_short_distance_dec25.md)
**d15ad761d9ce7ffdf0b246d21c0c47e56441c27b**, the color basis
has squared length $1/4$ for the quadratic link metric.
Consequently the degree-zero curl covariance is
$$
     \widehat K(p)=4 E(p)E(p)^T/|p|^2 .
$$
Indeed $H_s(0)=1$ in Short (5), the link inverse contributes
the inverse Laplacian on the transverse space, and the
clover average is one at zero momentum. The angular mean
of this matrix is $2I_6$ since the angular mean of
$p_i p_j/|p|^2$ is $\delta_{ij}/4$. Equivalently, with a
spherical principal value for the mean-zero angular part,
the contact is $2I_6\delta_0$. Dropping it would change
the divergence. The full symbol gives $c=4\pi^2\kappa'=4$
in (6).

In (4) the periodic symbol acts on the periodized Fourier
transform of a compact smooth test. That series converges
absolutely. A point value at zero frequency has no effect on
the integral. Short, Lemma 3(d), gives an $O(|p|)$ error
near zero, with constants controlled by $P_q^C$.
Outside its comparison ball the global bound suffices after
allowing the inverse radius. The same argument covers every
copy of the cube. The integrated error is bounded by
$$
  \frac{C P_q^C}{M}\|\phi\|_{C^8}
               \int_0^\infty \frac{r^4}{(1+r)^8}\,dr .
$$
The support bound is fixed and translation to another grid
site preserves this argument. Thus (4) controls the contact
as well as the tail.

The replacement of a first curl moment on closed affine
tests by a representative on all arrays is legitimate by
the exact forward Bianchi identity of Moments (4). After
shifting the physical root, the terms in the negative
near displacement differentiate the profile **and** the
far line. The positive far displacement differentiates
only that line. The remainder uses the absolute bounds of
Moments (7) with at most one logarithm. In the weak estimate
the first-order factors are smooth and separated from the
far singularity. Translating the near line to zero allows
derivatives in the other two variables to fall on smooth
factors when estimating the remaining grid sums. Fixed
higher profile derivatives suffice. These estimates give
the error of Spin rank (6) on (1).

## 3. Two independent blocks of tests

With $A$ the left Dirac derivative gives
$-2\mathsf C^{-1}\delta_0$ in field order. Its two
contractions across $X_i,X_j$ have signs plus and minus.
This gives precisely (5). For $B$ the divergence at $x$
kills the longitudinal part and leaves
$$
 -4(\delta_{\nu j}\partial_{y_i}
           -\delta_{\nu i}\partial_{y_j})\delta(x-y).
$$
Integrating in $x$ differentiates $f W$ at $y$ with a
positive derivative sign. Either curl in the square may
be hit, giving $-8$ in front of the oriented difference
in (6). The other equation in each test acts on a far
line where its free derivative vanishes.

At a nonzero separation the $F X$ matrix is the tensor
product of the invertible curl and spin matrices times
three colors. For $A$, choosing $j\ne i$ and reading the
outgoing $j$ component recovers all four columns of $u$
for each plane. In the $B$ limit take $f(y_0)=0$ with
one nonzero coordinate derivative. For each $\nu$ choose
a different direction $\mu$ for that derivative. This
leaves one signed row $F_{\mu\nu}\cdot W_\nu$, with the
term containing $f\,\partial W_\nu$ tending to zero.
These arguments give ranks 24 and 16 using the same
far basis. One can first fix the profiles equal to one
or affine on a neighborhood of $y_0$ and zero near $z_0$.
Continuity of the resulting separated pairings preserves
both minors on sufficiently small fixed balls.

## 4. Relative coordinates in the two limits

The 180 separated tests on a complement use Short (9)
with the derivative profiles in $a_q$ units. Their kernel
on the full space contains $I_q^{-1}\mathcal N_{9/2}$
and has dimension 136, proving equality by Equations
(15). The correction to a free vector costs
$O(\varepsilon_q)$ before applying $I_q$, hence at most
$P_q^CM^C\varepsilon_q=o(1)$ on the forty measured
entries. This supplies **one fixed** successful $q$.
The rank assertion concerns the simultaneous family of
allowed measurements. The selected tests stay fixed as
the cutoff is removed at fixed period and then the
period increases.

Only $T$ carries an exterior letter on the $B$ tests.
At this fixed $q$ its whole finer neighborhood misses
the variation by a positive gap. The identity term in
the gluino deletion vanishes. The remaining exponential
decay absorbs the polynomial costs including Equations
(13). Separated §4, (3), admits a bounded factor on the
whole history, covering the near gauge measurement after
taking out its fixed bound. This argument takes no link
derivative. The gauge part of the variation still includes
the derivative of the conditional law.

Equation (7) controls $D_Nb_N$ in map norm on the fixed
136-dimensional space. Invertibility of its limit on $W$
gives the quotient in (8) by inverting the **product** at
finite cutoff. Both finite factors are then invertible.
After the exact subtraction in (9) the first 24 rows on
$U$ have the invertible limiting Schur complement. Their
common raw left factor cancels in (10). These arguments
work first for each sufficiently large selected period,
then in the period limit. The two ratios converge in norm
even though convergence of the unweighted matrices has
not been shown.

In the notation of the proof put $U'_N=U-W\lambda_N(U)$.
The two coordinate maps on $W,U'_N$ give the two identity
blocks and zero cross blocks. Thus the complementary
projection in §4 has rank 96, with image precisely the
preimage of the finite summations by parts. Transport by
Null §2 gives their limiting plane. On every fixed test
the primary factors through the same 40 columns. For
$\lambda=0$ the remaining pure gluino operation vanishes
on tests with separated exterior letters by the argument
of (7), while the chosen $B$ tests already detect every
nonzero $\lambda$. This identifies the 24-dimensional
pure gluino subspace intrinsically in the quotient.

## 5. Checks and scope

I ran the following in the research directory with Python 3.12.14.

~~~sh
python3 -I -B -W error check_overlap_odd_rank_dec27.py
python3 -I -B -W error check_overlap_spin_rank_dec27.py
python3 -I -B -W error check_overlap_gluino_dec27.py
python3 -I -B -W error check_overlap_schedule_field_equations_dec26.py
python3 -I -B -W error check_overlap_variation_dec27.py
~~~

The new checker passed 14,976 divergence entries, invertible
minors of sizes 24 and 16 after removal of the far matrix,
and 28 relative coordinate trials. The earlier scripts
passed 4,608 Pfaffian, 1,029 shift and 128 subtraction
checks, 6 gluino tests, 2,670 equation comparisons and
15 variation tests.

I independently used $\gamma_i=\sigma_1\otimes\sigma_i$
for $i=1,2,3$, $\gamma_4=\sigma_2\otimes I$ and
$\mathsf C^{-1}=\gamma_1\gamma_3$. At separation
$(1,2,-1,1)$, omitting common nonzero scalar factors, I
computed exact ranks over the Gaussian rationals. The
curl, spin and combined far matrices had ranks 6, 4 and
24. Keeping that far matrix in the responses gave rank
24 on the $144\times24$ array and 16 on the
$576\times16$ array. Averaging the homogeneous curl symbol
over all 384 signed permutations of $(1,2,3,4)$ gave
$2I_6$. In three rational systems with 136 input directions
and differently scaled raw bases I also checked both
finite left quotients, annihilation by both raw maps and
idempotence of the complementary projection with trace
96. These checks test finite algebra only.

**Limits of acceptance.** The two primary families converge
on lists without secondary incidence, including coincident
dimension-three bilinears. General products retain the
completed operations. Further work is needed on the
separate contacts and current substitution of E10.2, the
common local quantum breaking and uniform remainder of
E08.2, and the full normalized transformation, mixing and
improvement freedom of E12.2. In particular the pure
gauge lift on arbitrary exterior measurements and the
ratio to the physical current normalization $Z_N$ remain
open. No grade or completion is assigned.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao,
27 December 2026 UTC.
