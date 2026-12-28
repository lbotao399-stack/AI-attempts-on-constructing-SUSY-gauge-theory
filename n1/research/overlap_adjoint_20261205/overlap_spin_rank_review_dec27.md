# Scope review of the sixteen measured spin variations at weight four

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E08.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/contact_review, a distinct same-family
internal AI reviewer. 27 December 2026 UTC.

**Research ACCEPT** for the conditional theorem and (1)–(8) of
[Spin rank](overlap_spin_rank_dec27.md)
**8a3db1e2973ee21afa068252b6079a4616edc9dc** and the stated finite
scope of the [checker](check_overlap_spin_rank_dec27.py)
**0c389c9704968566dd146d843301d8a5ee175e9e**.
I reviewed commit **c3044d17bb01c3252d5d249c2a5d5d65d85ea73b**,
tree **89e87123aca3bcca56fa0d745879cac3b76dbe54**, on input
**0ac81f7de9ce39464842472c35c58373ab7bfd59**. All 22 local
references match their blobs at both commits. This includes the
[Window](overlap_gluino_window_dec27.md)
**143292b31c0dcf22f2c15ca0c69f3e392a8d90aa** and
[Moments](overlap_gluino_moments_dec27.md)
**ca5ca3d599f92fbbe5b6d59509c4f6e8c83b3940** inputs from
[#1083](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1083).
The odd rank calculation there supplies no assumption of full rank
for the present even matrix.

I assume the cited adjoint estimates with their hypotheses and
the November inputs in §§7–16 and 118–120 of the
[manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the massless adjoint Majorana half-overlap, periodic
fundamental $SU(2)$ links, four antiperiodic spin axes, trivial
imposed center, zero angle, original vacuum division and all
saturations. Keep the zero vacuum energy selection of Symmetry,
Proposition 1, the fixed references, the row basis and the
projection of Calibration. At each fixed interior $q$ take the
cutoff limit at fixed selected period, then the period limit on
local measurements. Only then increase $q$.

## 1. What the measured identity tests

The $X_i$ in [Words (1)–(3)](overlap_occupied_words_dec24.md)
**72170af7001bbbb355ebe1409d7f09eb4df5b1f1** anticommute even at a
common site. The spin-independent guard thus preserves the six
antisymmetric pairs under a spin matrix. In field order each
bilinear has the factor $\mathrm i^2$ relative to its ordered
operators, including the physical input in (4). For the latter
the minus and the reversal to equation-first order cancel.
The symbol $2D(p)=\mathrm i\gamma\cdot p+O(|p|^2)$ fixes the
derivative unit. Deletion (2) takes the transpose of
$(1-D)\mathsf C^{-1}$ and uses the odd multiplier sign.
The resulting matrix before $1-D$ is exactly
$2a_r^4 h_N^{-2}\mathsf C^{-1}\alpha_{d,N}$.

In Incidence (3) the physical spectator list is empty. Both
observations belong to one measured exterior word. Thus the
constant in Incidence (4) subtracts just the mean of the
distinguished physical insertion. Treating the two centering
numbers as constants of the test leaves the derivative acting
only on its letters. The finer displacement divided by $a_q$
is bounded by $C(1+J_s+s-q)/M=o(1)$. On each path the spin
profile takes the prescribed constant value. Only $A$ varies.
The remaining centering of $B$ gives $D_q n(G(I_qV))$ with
$B$ indexing the rows. This proves the orientation and
centering of (3) on the physical null space. The substitution
uses Proposition 118.6, (118.15)–(118.17), pp. 954–955,
on the entire ordered word. Lemma 118.7 would require a gap
to factor the averaged substitutions.

## 2. The overlapping starts and scalar comparison

Before level $s$ only the physical singleton is present in
the cell. Even a large scalar shift at these earlier levels
drops out by taking the connected coefficient. At $s$ the two
new stencils enter on the left of the **same** incoming ket.
Hybrid (2) needs disjoint source labels. Its bounds charge the
actual old packing and each new end including failed masks,
so overlap of sites creates no extra input or factor of volume.
Each added label costs $O(M^3 h_s^2)$ up to scale polynomials.
The total norm has no child count. After the weight $29/10$
the linear factor is $C_jL^{-1/10}$, and at most two joins are
needed in a cell. The smaller radius of Window §3 absorbs the
extra powers of $M$ and $P_q$ with at most three labels per
cell. Reflection applies before the flat comparison.

For three even labels all three partitions into a pair and
a singleton occur. In the logarithm the coefficient of the
product of the three means is $+2$. This equals the centered
third moment in (2), including a possible one-label number
from the quadratic physical start. Removing early scalars
before bounding the error leaves only the polynomial costs
of Window (6) to invert the in-cell subtractions. The same
argument applies on every sublist and with one differenced
input. Consequently Short (26)–(27) can be applied to the
old input alone before the first join.

In the flat calculation every connected matching of the
three quadratics has exactly one edge on each side of the
triangle. A pair internal to any one vertex isolates it.
The two old ends are projected and the four new arguments
are raw. For the flat graph $G'$ and occupied projection $P$,
the mixed contractions reduce by $PG'=G'$ and
$(1-G')(1-P)=1-G'$. These identities hold for each edge
inside the signed minor of Rectangular (6)–(7). The
new-to-new edge retains the raw contraction. The remaining
open ends agree by their ranges, so Phase (2) composes on
the later regular steps. This argument retains the ordered
complement on reversal. In replacing the finite products
one kernel at a time there are at most three lines, and each
error has the gain of Window §5. The factors exponential
in $K$ in this estimate are accompanied by $t_q$.

## 3. Reading both spin moments

Columns §1 preserves slot number in the stencil lift. At
weight four the spin part here has two slots and one
derivative. The divided open remainder in Short (25)
has ratio $C_j/L$. Two coefficient extractions in Short
(17) on the common box cost powers of $1+b_s$ with the
supremum over descendant tests inside the norm. The
exponential tail absorbs the count of descendants outside
the box as in Moments (3). Pairing with both orders of
independent exterior arguments recovers the antisymmetric
coefficient once.

At each descendant two constant tests give zero, hence
also zero against the first profile moment. A derivative
of a band projection on an affine argument adds only a
constant. The one-affine reading has net scale
$M_{s,t}^{0+4-4}=1$, with the two reading weights $h_s$
canceled by conversion to unit letters. The raw two-line
test has outside power $M^0$, whereas the triangle has
$M^{12-9-2}=M$.

The shift of the physical root fixes the entire near
kernel including the analytic equal-site part. Keeping
the exact far kernel until cancellation of the constant
term is essential at this power of $M$. The Taylor error
after summing against the two-slot bound and the first
line of Moments (7) costs $P_q^C/M$. The first moments
multiply the weak spin error $P_q^C(1+\log M)/M$.
In (7) the terms in $-\xi$ differentiate the entire
product $f W$ with minus sign, hence give the distributional
derivative on the near line. The $+\eta$ term differentiates
the far line, whose Dirac derivative vanishes on the support.
There is only one potentially singular edge.

The field-order pole has left Dirac derivative
$-2\mathsf C^{-1}\delta_0$ by the area $2\pi^2$ in
Charges (1). The signs for the second letter paired with
the third and fourth are respectively plus and minus.
Skewness converts their coefficients to the two replacement
terms of Calibration (2) with $g=2\mathsf C^{-1}a$.
The color metric joins the remaining two letters without
an extra sum over a closed color loop. This gives (5)
including its sign and normalization.

## 4. Passing from free tests to physical equations

The six-dimensional separated matrix is invertible at
point separation by the second exterior power of the
spin matrix. Small nonnegative unit-mass smears keep it
invertible. In the full source space the dimension is
$85+5\cdot6=115$. The free nullity is $24+16=40$.
A finite basis of separated tests on the quotient therefore
has 75 members. For this fixed list Short (9) gives the
operator error $O(\varepsilon_q)$ including the one-point
subtractions. The factors $a_q^{|\gamma|}$ ensure the
rescaled profile derivatives are fixed. Equations (15)
gives the physical nullity 40, so the kernel of the tested
map is exactly $I_q^{-1}\mathcal N_4$.

The correction in the fixed complement costs
$O(\varepsilon_q)$ in free coordinates. Window (2) makes
$P_q^C M^C\varepsilon_q$ vanish. This rate is important
because convergence of the null subspaces alone would
leave the error in the measured test uncontrolled. Applying
$D_q^{-1}$ and Calibration (3) now proves (8). One fixed
large $q$ gives a 16-dimensional space of physical vectors
with independent images. Calibration gives the successive
norm limits on that fixed space, hence converging inverses
and kernel projections. By [Null §2](overlap_schedule_null_operators_dec26.md)
**bd745e458279910f444eaa5ad59139a968b680b9** the projections
onto the finite null spaces along the fixed complement
converge in the same order. Thus the 24-dimensional kernel
is the limit of the transported summation-by-parts spaces.
No limit of an individual bare row is required.

## 5. Finite checks and limits of the verdict

I ran the following with Python 3.12.14 from the research directory.

~~~sh
python3 -I -B -W error check_overlap_spin_rank_dec27.py
python3 -I -B -W error check_overlap_gluino_dec27.py
python3 -I -B -W error check_overlap_variation_dec27.py
python3 -I -B -W error check_overlap_schedule_field_equations_dec26.py
python3 -I -B -W error check_overlap_schedule_short_distance_dec26.py
python3 -I -B -W error check_overlap_current_phase_dec25.py
~~~

The new check passed 4,608 Pfaffian entries with eight
rank-16 maps, 1,029 shift and Taylor identities and 128
connected subtractions. The others passed respectively
6 tests, 15 tests, 2,670 comparisons, 12,838 comparisons
and 5 tests.

I also compared 160 ordered words of four raw and two
projected arguments with direct exterior action on a
four-mode wedge, including all 20 placements of three
creators. For an independent sign check I used rational
quadratic forms on six antiperiodic sites. With a centered
difference $d$, $\gamma=\operatorname{diag}(1,1,-1,-1)$,
a skew invertible $c$ with $\gamma c$ symmetric and
$K=d\otimes\gamma+\mu I$, I used $S=-2K^{-1}(I\otimes c)$.
For antisymmetric coefficient matrices $u,p,b$ in the
convention $X^TuX/2$, the connected triangle is
$$
 -\tfrac12\operatorname{Tr}(SuSpSb+SuSbSp).
$$
For $\mu=0,2$ and profiles taking values one and zero on
the respective observation supports, all 1,152 entries
agreed with $D n(2ca)$. The ranks were 6 and 16 in
both cases, including nonzero one-point traces in the
second. This is a finite algebra check only.

**Scope.** The result gives the even weight-four spin
action on measured words with the low-field lists of
Calibration (7), including their coincidences. It leaves
open the separate contacts for arbitrary physical
composites and the current substitution of E10.2, the
common local breaking coefficients and uniform remainder
of E08.2, and the full normalized supercurrent action,
mixing and improvement freedom of E12.2. In particular the
odd gluino equation still requires its normalization
relative to the current. No grade or milestone completion
is assigned.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao,
27 December 2026 UTC.
