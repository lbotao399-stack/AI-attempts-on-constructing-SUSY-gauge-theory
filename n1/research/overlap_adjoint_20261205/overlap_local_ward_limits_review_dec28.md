# Independent review of the completed six-term Ward limit

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 28 December 2026 UTC.

**Accept [the limit and finite identity (3)–(12)](overlap_local_ward_limits_dec28.md)**
under the cited hypotheses at working-tree blob
**09e40adbad22748f243e378db158a8379f133ea9**.
I verified [Near](overlap_local_ward_incidence_dec28.md)
**39dcf4cad175eddb0bda9a7dcb317680d38b5183**,
[Separated](overlap_local_ward_separated_dec28.md)
**f95ac7e577aa2c0c487724bbaecdda9f9cf1dc55**,
[Count](overlap_local_ward_count_dec28.md)
**6fe99629fe49e47eff333bb7e856a4a6966047c8**,
the other 29 pins against main
**3854b445723dc42df7d2602ccdbc5ff6c3feaca7**
and November PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.

Keep the selected massless SU(2) adjoint Majorana half-overlap,
trivial imposed center, zero angle, smooth collar, periodic links,
four antiperiodic spin axes, positive exponent, fixed orientation,
all saturations and original common denominator. Use Selection
with its almost-every-coupling and energy hypotheses. I use
the source names of the note.

## Placement at a collision

For a continuing microscopic singleton fix the unpaired
labels $A$ and their fine sites. Write $G_A$ for (2),
$F_q$ for the physical pair product at level $q$ and
$\Phi$ for the test. Before the incident physical terms,
the two comparison-current tests in (3) sum to
$$
  G_A\partial^c\Phi-\partial^c(G_AF_q\Phi)
   =\partial^c((1-G_AF_q)\Phi)-(1-G_A)\partial^c\Phi .
$$
This is (4) for the positive central difference. Reversing
the order of the derivative and the new cutoff in just
the first line would change (4). For the entirely
retained curvature comparison the corresponding test
is $(1-F_q)\Phi$. There is no elementary cutoff on that
retained field. The microscopic force keeps both internal
mesh profile readings of MeasuredForce §1.

The change in the row itself is supported by
$1-G_AF_q=(1-F_q)+F_q(1-G_A)$. A difference enlarges
this support by at most the fine spacing $a$.
The initial blocks, numerical operations and inherited
pair events have the support in Approx §3 and Events §4.
Inverting Near (4) before summing the designated sites
restores the operator coefficients, including the
shifts at both arguments of a difference. No smallness
of these individual inverse terms was used.

## Norms and the cutoff limit

Hold the period $d$ and the event level $q$ fixed.
Take the retained level $t$ large enough for the gaps.
On a separated tensor piece use the alternating difference
on $A$ described in §3. The coefficient from any subset
$B\subseteq A$ then has multiplier
$$
  \sum_{\substack{B\subseteq L\subseteq A\\\mathrm{subsets}}}
       (-1)^{|A\setminus L|}
       =\mathbf1_{\{B=A\}} .
$$
The scalar forms are unchanged. Each active site
therefore has its own support restriction in Separated.
The $2^{|A|}$ cost is independent of the number of cells
and widths. The nonempty contribution costs $a^{1/20}$
for a linear insertion and $a^{1/40}$ for the gauge
equation. On the empty set Separated (4)–(5) also
apply with all unpaired weights zero. Adding the gauge
equation to the variation gives the gluino row of (1).
For the failed roots the choice $\epsilon=1/4$ in
Separated (2) gives power $7/4$ on $S_N$, and
$S_N^{3/2}/\log M$ tends to zero in the notation
of (6). These comparisons give (5)–(6).

With separate order $r_0$ and $b$ positions the
test Fourier decay after all separate costs has order
$$
   (r_0+4)b+2-r_0 b=4b+2 .
$$
For the fixed multiplier the same calculation replaces
$b$ by $b+|A|$. Both exponents exceed their frequency
dimensions by two. Larger product cutoffs on the outside
of each expansion preserve the separation. The positive
difference of the product on the second line costs a
single extra derivative of the smooth tensor and at
most $a$ of the margin. This uses no derivative of a
within-cell weight. The supremum on the common graph
is taken before the two summations.

For a surviving current use Separated (1) before Hybrid
(1) on the physical marginal. This yields (7) with
the latter error independent of $t$. A consumed
singleton, including a numerical block, uses Sewing (2).
In (8) Curvature (5) gives $|\mathsf w(G)_3|\ge1/2$
eventually. The remaining column has third coordinate
$c_3-c_3=0$. The physical comparison of MeasuredForce
(5) acts on the whole lift with cost $|V|$ at the
retained step. Curvature (4) and §6 give the other
side after Sewing, for each loop with its own incident
coefficients and divisor four for side two.

For (9) the difference of the two local tables uses
the **joint** site mean of Table §4 with error
$C y^{-1/60}$. The absolute local weights are summable.
At intermediate gauge side $u<h$ the Haar standard
deviation in Averages §4 costs at most
$$
                C_d(au)^2\le 9 C_d y^{-6}.
$$
Use its mean comparison with power one in $a$.
The remaining product has a uniform Haar second moment
by the rotation argument of Sewing §4 and Table §4,
also for the deterministic square budgets. Thus
Cauchy–Schwarz applies before any Borel test. Telescope
at fixed degree. This proves (9) and allows the **same**
discrete measured factor in (10).

## Common choice and current

For each fixed stage first pay the lower-level errors
by choosing $t$, then the finite $t$ errors by the
cutoff onset. Use the finite net on the smooth physical
tests of Prescription §4. Event deletion in the physical
limit costs $C_{s,d,I} M_{0,q}^{-1/8}$ by Events (6).
The comparison to the resulting physical product with
the finite measured factor precedes graph stabilization.
This gives a bound independent of the stage on each
fixed tail. The maximum of the two square-root tail
costs in Schedule §5 goes to zero on a fixed completed
row. Absolute Borel costs on a common observation space
allow the same telescoping after coordinate expansion.
The fixed-graph limit uses the stipulated profile
regularity and selected sequences. Volume (1)–(4) then
apply on local lifted supports. The proof needs no
uniform convergence over moving unit vectors.

By Weights (2)–(3) the six limiting trace weights sum
to one. Thus their total in (11) is the negative trace
current on the positive profile derivative. Subtracting
the variation leaves the complementary current.
Already at finite cutoff Near §4 cancels the second
lines on every active set. The first lines have the
same linear operation, so Absolute (9) gives (12).
Adding the stated finite current change restores the
full current. The original link velocity and whole
Borel transpose have the conventions of Absolute (10)
and Order (2).

## Finite checks

I inspected and replayed [the repository checker](check_overlap_local_ward_dec28.py)
at **bcca577c2b8c037aa8b67d5a5cada10fe7998168**
with `python3 -I -B -W error check_overlap_local_ward_dec28.py`.
It passed 201732 checks in 30 groups, including 141
source comparisons with repetitions. Its exterior
products keep the scalar and active factors separate.
Its cycle and exponent tests verify the stated finite
arithmetic. All twelve in-memory changes I tested were
rejected. These changed single and triple shift signs,
the scalar mask, shuffle, inverse, subset sign, deletion
power, local gain, partner slot, profile placement,
summation sign and one seam sign.

My separate exact checks covered 1533 prescribed-subset
extractions, 79914 derivative and retained test cases,
4224 current projections, 26880 Fourier order pairs
and 324 square-budget truncations. The acceptance is
for the completed products at one distinguished
microscopic position. It gives no separate limits of
the enlarged bare contacts, arbitrary history tests,
simultaneous unrestricted cutoff and volume limit,
or spectral gap.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
