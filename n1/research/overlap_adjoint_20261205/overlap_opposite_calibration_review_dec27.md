# Scope review of the opposite-spin calibration

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205. Adjoint overlap E10.2, E08.2 and E12.2.
Li Botao, operator. The author is OpenAI Codex GPT-6 /root.
I am OpenAI Codex GPT-6 /root/contact_review, a distinct
same-family internal AI reviewer. 27 December 2026 UTC.
I also reviewed the [preceding measured current calculation](overlap_current_measurements_review_dec27.md).

**ACCEPT** the conditional results in
[Opposite (1)–(7)](overlap_opposite_calibration_dec27.md)
**d7003188eb3d09a7a48ea8044471a571736f8497** at
**31fc4de45bd84e06ab8f4e641d0a9e308257dac8**, tree
**6191d1727c14d62205198355ed702fb655bbc18e**, on input
**bab1695dda617bdc19b150f3987025884390ce2c**.
I matched all 25 cited local inputs to their git blobs at
both commits. My verdict uses those estimates with their
hypotheses, including the zero vacuum energy selection and
the stated common reference and projection choices.

In the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Lemma 118.5 and Proposition 118.6, pp. 953–954,
transfer the ordered insertion with shared substitutions.
Lemma 118.7 gives a factorization only with the stated
support gaps. The present calculation does not require one
for the measurement and the variation. It keeps the entire
massless adjoint Majorana half-overlap, periodic fundamental
$SU(2)$ links, four antiperiodic spin axes, zero angle,
trivial imposed center, saturated coefficients and one
vacuum division. Limits are taken at fixed selected period
first and then on local reads.

## 1. The first equation on its own

The centered gluino variation of a clover multiplier
contains no derivative of that multiplier and has just
one deletion on the measurement after the incidence
subtraction. Its tagged coefficient has one passive end.
The reduction of [Measurements §§2–4](overlap_current_measurements_dec27.md)
**b97b4bca6c82e024262daf4311b9ee9956e04611** is linear in
these births. The estimate on the difference from the
retained terms does not use convergence of the full current.
The constant in (1) includes the growth bound on the
chosen sequence $b_N$.

The inverted chirality lift times $\rho^{-1}$ acts as
$-\mathrm i$ on **each** chirality of an ordinary letter.
Consequently a homogeneous physical monomial with $k$
letters, $n$ curvature factors and $d'$ covariant
derivatives has character
$$
     (-\mathrm i)^k(-1)^{d'}=\mathrm i^{4n+3k+2d'} .
$$
For a marked coefficient with constant profile, this
remains the label character after transport and after a
hit. In [Charge, Lemmas 1–4](overlap_schedule_charge_equivariance_dec27.md)
**774f7d196de902755b396a1c8f978bb5ead849b0**, it is the
filtered reading kernel and the reset onto the resulting
columns that are equivariant. An isolated differentiated
band projection can mix the chiralities. The proof uses
the full physical arrays. The spin test at the last
reading is constant. The placements and lifted profiles
transform with the whole parent calculation by
[Reflection §5](overlap_schedule_reflection_dec26.md)
**beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.

The passive end is the covector supplied by differentiation
of the measured insertion. In this calculation its charge
action is trivial. It follows the actual spin-preserving
column, never participates in an occupied contraction and
is identified with the measured source only at the end.
The occupied pairs conserve ordinary charge. Hence this
independent choice of action extends to the **arrays**
before evaluation, including their signed corrections.
Applying the rotation simultaneously to the final measured
word would not give this argument.

For the plus equation the microscopic birth has inversion
sign plus, since the clover and skew pairing are even and
the overlap intertwines the two lifted spin actions. With
only weight-four hits its required character stays plus.
The constant curvature reading with a minus covector is
odd. Thus all its readings vanish, including the proper
subset forcings of [Curvature (6)–(7)](overlap_passive_curvature_dec27.md)
**7ce1679bad01e2211930aac400b32fdef6694718**. In particular
the backward sum is zero here. After one weight-$7/2$
hit the required character becomes $-\mathrm i$,
whereas $\zeta'_- X$ has character $+\mathrm i$.
The spin subtractions consequently vanish as well.
For minus output both comparisons reverse. The profile
remainders and the first crossing to deficit at least
one retain the estimates of Measurements, including the
$M^{-1/2}$ gain before subpowers on the latter terms.
This gives the absolute $M^{-1/3}$ bound at fixed $s,d$,
including the graph. No character of an arbitrary Borel
test has been assumed.

## 2. Why the 24 columns have full rank

I checked the free rank also by taking the first axis
parallel to the nonzero displacement $x$. Up to a nonzero
scalar the Hessian entering the Maxwell two-point matrix
has diagonal $(-3,1,1,1)$. On two-forms the relevant
operator adds the two diagonal entries, giving $-2$
on three planes and $2$ on three. The spin matrix is
invertible since $(\gamma\cdot x)^2=|x|^2$ and the
charge pairing is invertible. The color contraction
is a nonzero scalar. This proves rank 24. Smoothing on
the separated balls preserves the rank for sufficiently
small balls. The profiles may first be rescaled to the
norm balls of [Short, Theorem 1](overlap_schedule_short_distance_dec26.md)
**405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2** and the
finite factors restored by linearity. Choose $q$ after
the profiles. At weight $7/2$ there is no smaller odd
field to carry a derivative on the test. Thus the two
fixed changes of basis preserve the rank.

The extension of [Detector (4)](overlap_curvature_gauge_dec27.md)
**69042975e1d9bbeacd82ed3324b76ff3aa3908df** uses one
difference of starts and one physical partner in each
cell. The two odd entries form an even cell. Both starts
obey the same reflection rule, with the sign restored
on reversal. There is no singleton scalar. For a group
of one label at weight $7/2$ the bound with loss $1/40$
is $C M_{0,l}^{-19/40}$, and below the retained start
the difference gains $M_{l,t-1}^{-1/20}$. This pays the
distinguished weight $M_{l,t-1}^{1/40}$. The extra
restoration cost on $b$ groups is bounded by
$L^{2(b-1)/40}$ as in Detector and fits in the same
support gain. The filled-cell root therefore gives
the required bound uniformly in the large periods.
A comparison constant allowed to grow with $d$ would
not suffice for the choice of a single $t$.

At this $t$ the retained stencil has only a clover
and one letter. The guards are path guards independent
of the spin of that letter. Plane reversal reverses
the plaquette path with the same support and prescribed
orientation sign. The prescribed signed average stays
in the span of the 24 measured columns. Thus the retained
matrix factors as $A_{d,N}B_{d,N,t}$ in the chosen order.
A lower singular-value bound on that product gives
$$
    \gamma\|z\|/2\le\|B_{d,N,t}^\dagger A_{d,N}^\dagger z\|
                 \le C_t\|A_{d,N}^\dagger z\|.
$$
The two limits of $A$ preserve this bound. Neither convergence
of $B$ nor a bound on $C_t$ uniform as $t$ increases is
needed. Both spin chiralities in this matrix are necessary
for the claimed reconstruction of a possibly mixed row.

## 3. Normalization, signs and absolute errors

Using the actual finite multiplier of
[Projection (4)–(7)](overlap_curvature_projection_dec27.md)
**dc0b08dd826d19f136e698d31c973742f24b7e44** cancels
the gauge primary exactly. For the list of weights $3,7/2$
a surviving secondary requires precisely one $7/2$ field
and no relative derivatives. At weight four the only
nonzero variations are the sixteen gluino rows. With
$K=(1-D)C^{-1}$, the sign of the single gluino multiplier
and $K^T=-K$ give $-2K^T\alpha=2(1-D)C^{-1}\alpha$.
Restoring $a_r^4 h_N^{-2}$ yields (3) with the matrix
on the indicated side of $1-D$. The left-deletion sign
is canceled by restoring the replaced odd letter to
its position. The tag of the equation together with
the incident odd source is even. In the chosen order
of (7) it passes the partner tag with sign plus.
For a different position of that incident label its
permutation sign must first be included.

For a matrix unit of row $\sigma$ and column $\chi$,
the $Dg$ correction with passive index $\tau$ has
inversion sign $(\tau\sigma)\tau\chi=\sigma\chi$.
Ordinary charge forces the active constant spin at the
reading to have chirality $\chi$. Thus its inversion
sign is $\tau\chi$, requiring $\tau=\sigma$.
This applies to each signed reset of
[Hits (2)](overlap_marginal_hits_dec27.md)
**040b0ea1ceb9c61557941c00b36f3505e49a0d6d** and proves
(5) for the empty-set map and its identity summand.
In particular an unbounded complementary row cannot
contaminate a measured row through this constant map.

The primary error is $O(M^{-1/3})$. On the secondaries
the absolute error of Hits times the coefficient bound
is $O(M^{-1/3+1/12})=O(M^{-1/4})$. One must keep
$m_0$ until after recovering the rows, since its slower
convergence to the identity need not absorb the allowed
growth. The local tests equal to one on the finer
neighborhood and zero at the separated partner kill
the partner secondary. For one fixed plane multiplication
of (7) by $A_{d,N}^{-1}$ recovers a column supported on
the four spin entries of that plane up to the stated
vanishing error. Taking the cutoff limit first and
using $m_0^{-1}\to1$ gives precisely $P_-g_N$ in the
limit. The period limit then uses the fixed detector
and the local spin estimate. This is a recovery of
the weighted coefficient. It does not show that the
recovered map is nonzero or of full rank.

## 4. Finite checks and scope

I ran the following from the research directory.

~~~sh
python3 -I -B -W error check_overlap_opposite_dec27.py
python3 -I -B -W error check_overlap_schedule_charge_equivariance_dec27.py
python3 -I -B -W error check_overlap_curvature_dec27.py
python3 -I -B -W error check_overlap_current_measurements_dec27.py
python3 -I -B -W error check_overlap_marginal_dec27.py
python3 -I -B -W error check_overlap_variation_dec27.py
~~~

The [new check](check_overlap_opposite_dec27.py)
**d20441b5957a1ec6e40e5f793d2e68391ae6d38a** passed
465 field characters and 112 reading comparisons,
retained 64 of 256 matrix entries and recovered all
24 test rows in the rational example. The other checks
passed 1,750 charge tests, 6 curvature tests, 1,024
contact cases with the transport and column controls,
6 marginal tests and 15 variation tests. These checks
concern finite identities.

The primary suppression includes fields through weight
four. The calibrated secondary formula is for the
thirty lower fields, with centered opposite measurements.
It does not supply the complementary spin rows, a limit
for the unweighted coefficients or the generic separate
link and curvature limits. No milestone completion,
cross-family sign-off or grade is assigned.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
