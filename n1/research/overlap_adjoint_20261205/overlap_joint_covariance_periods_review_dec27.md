# Scientific review of the six external center periods

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D11.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer. I also reviewed Graph,
Births, Kinetic, Joint, Data and Profiles on this branch.

**ACCEPT [Periods §§1–3, (1)–(6)](overlap_joint_covariance_periods_dec27.md)**
at **0baa8e5ec7379551a5ec7088275a966aa3ea9905**.
All fourteen inputs match disk and
**40151064dec817cc1ebeea2746b0e9f24de30dd6**.
All except Surface also match main
**b395e2c4c8bf5730de613af2549a4cb3ec85e109**.

## 1. Common sequence

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
and the stated upstream hypotheses including the
common ordered product in Proposition 118.6 and
Lemma 118.7. Keep the massless adjoint Majorana
overlap, periodic fundamental $SU(2)$ links,
four antiperiodic spin axes and zero angle of
[Spin declaration §§2–4](../../milestones/overlap_spin_1_12.md)
**9e1dfdac39a5b1a1a4a06d1c171c24ad33790848**.
Use the same actual bare coupling at each depth
$N$ and period $d$ as in
[Selection §§1–2](overlap_full_action_selection_dec26.md)
**c47c278f5e4a4b6394f08b686e5bd419a4420732**
and [Original trajectory §§1–4](overlap_antiperiodic_common_dec25.md)
**7b906167516995dad0b39bbe0d74309ae5ea4eb4**.

For spacing $a$ and fixed $d=3^i$,
[Inverse coupling (3)–(4)](overlap_occupied_running_dec24.md)
**52565373e8e22a80c3396679b6485691534042a8**
and [Running §§1–2, 6](overlap_running_witness_dec25.md)
**fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**
give, with the bare shift retained,
$$
 \frac{\beta}{\log(d/a)}
 =\frac{\beta}{\log(1/a)}
  \left(1+\frac{\log d}{\log(1/a)}\right)^{-1}
 \longrightarrow\frac{3}{\pi^2}.
$$
The side in sites, denoted by $N$ in the
external proofs, is $d/a=32\cdot3^{j+i}$
for $a^{-1}=32\cdot3^j$. Thus eventually
$d^3\le\beta\le d/a$ at each fixed $d$.
For a fixed support choose the tile parameter
$c_0$ with positive physical margin. The tile
side $n=16\cdot3^{j+c_0}$ gives
$an=3^{c_0}/2$ and $(d/a)/n=2\cdot3^{i-c_0}$,
even for $i\ge c_0$. The exponential estimate
in External sources (13) applies since
$4/3-3/2+4/60=-1/10$. This uses the
cutoff limit first. The separate faster
cubes do not generally give arbitrary fixed
balanced degrees with clover columns.

## 2. Classes and normalization

For coefficients modulo two, the product of
four circle complexes has degree-two dimension
$\binom42=6$ in cohomology. A double wrap cut
pairs to one on the corresponding coordinate
torus and zero on the other five. Hence equal
periods give a bond coboundary. On a compact
lift a finite dual two-cycle bounds inside a
containing box by the coordinate contractions.
This implies no equality of local expectations
between distinct winding sectors.

The sign map in
[Surface §§1–3](overlap_joint_covariance_surface_dec27.md)
**f75dc82d506de5a2e8860f9adef30cbbca1de9fe**
works over any initial sheet by addition of
cochains. Haar, corrected faces, the adjoint
operator and its kernel projection are unchanged.
Pull back the entire source. A closed cut cochain
negates a product of traced walks precisely at
odd total winding in its direction, forcing that
integral to vanish against an unchanged adjoint
factor. For a compact change, stabilization on
a finite graph requires the limiting graph
disjoint from the moved boundary. Open signs
retain the endpoint layers of Surface (5).

I used the external packet by operator
Renko6626 and OpenAI Codex in
[Issue 907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
and [PR 914](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/914),
with [Integration review](../overlap_d11_nonexact_center_flux_20261226/dot_integration_review_dec26.md)
**abdcc493049572a25819d7a32b5c657b5dc24e08**.
By [Index, claim and §§3–5](nonabelian_center_index.md)
**2d17682fdcb527df320e3797973cdd1b4a13802c**
and [External anchors §§1–2](../overlap_d11_nonexact_center_flux_20261226/anchors.md)
**e686669dd2444546b08c5de651ab5e9fe3053b64**,
the chiral dimensions $n_+,n_-$ are even.
Flat spin character interpolation preserves
the Wilson gap and integer index. With $h$
the complementary-plane parity in Periods §2,
$$
 \frac{q}{2}=\frac{n_++n_-}{2}
      =\frac{n_+-n_-}{2}+n_-\equiv h\pmod2 .
$$
Each nonzero first triple of bits gives four
choices of the complementary triple at each
parity. The zero triple supplies eight more
even labels. Thus 36 are even and 28 odd.
The oriented $p_m$ starts at $m^{q/2}$.
Strict-collar minimum-kernel neighborhoods in
External anchors give positive integrated
$[m^h]$ for all sufficiently large sides.
For odd labels the constant term is zero.
Larger kernels have zero weight in this
adjusted law but can enter other undivided
coefficients.

Using [External pressure (3), (12)](../overlap_d11_nonexact_center_flux_20261226/pressure.md)
**81f4852fd2fdfbe0ec1c12950ea25e2e38d889e5**
and [Signed split (S1)–(S3)](../overlap_d11_nonexact_center_flux_20261226/sheet/split.md)
**12feb159d13e6623e021556f84e3eb5976f66eea**
at the same parameters gives
$$
 -\frac{C(1+\log\beta)^{33}}{\sqrt\beta}
 \le \frac{\beta}{(d/a)^4}
        \log\frac{Z^\natural_{B,0}}{Z_{0,0}}
 \le \frac{C\beta^{5/8}(1+\log\beta)}{d/a}.
$$
Both ends tend to zero by (1). The unscaled
logarithm can still diverge within these bounds.

## 3. Marked law and weak limits

[External sources §§1–3, 5](../overlap_d11_nonexact_center_flux_20261226/sources.md)
**dfe5aeeea49276fe93888dd2dfeebebd852e5d97**
(18) gives the actual mass-zero skew contraction.
Under the odd adjusted law, $q=2$ almost surely.
The nonnegative conditional masses in (4) sum
to $\operatorname{Tr}(P_0)/2=1$. Translations
with the compensating sheet and spin changes
permute the site projections and preserve the
law, hence each site has probability $(a/d)^4$.
The compact profile bound (5) tends at fixed
$d$ to $\|H\|_\infty d^{-4}\int|\varphi|$
on the right, for spectator $H$ and profile
$\varphi$. No independence is needed.

A countable product of copies of $SU(2)$,
with an optional torus coordinate, is compact
metrizable. At fixed period the site marginal
tends to normalized Lebesgue measure by the
same Riemann sums, so the cut of the centered
lift is null. Restricting away from an arbitrarily
thin neighborhood of the cut costs at most its
marginal probability times a uniform bound.
At growing periods the lifted mark leaves
each compact set by (5). Every subsequential
joint limit on the one-point compactification
therefore has the site at infinity and the
selected marginal on the graph.

Take a further diagonal for countably many
fixed periods and all 64 labels, then one
period selection for the compact paths.
Subdivision, reversal and common endpoint
frame transformations pass by continuity
on each finite list of actual arguments.
The previously selected vacuum limits of
[Fixed limit §§1–5](overlap_joint_schedule_limits_dec26.md)
**61cffc261002b5877ff8a6035100c614e8fbff8b**
and [Volume §§1–4](overlap_joint_schedule_volume_dec26.md)
**48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**
persist. External sources §5 states its graph
result on the faster cubes. The compactness
argument here uses the anchored paths directly.
It requires neither a joint sampling across
labels nor limits on all Borel tests.

## 4. Balanced field order

In External sources (16) each of the $k$
equations must supply one ordinary row, so
only the vacuum $p_m$ of the ordinary
polynomial remains. Moving ordinary sources
past subsequent equations costs
$(-1)^{k(k-1)/2}$. The conversion to field
order costs $(-1)^{k(2k-1)}=(-1)^k$.
This gives (6) with $\det[-M^*]$ for the
mixed pairing (14). The odd extraction acts
on the whole mass-dependent polynomial,
including equation rows and contact correction.
Its balanced constant is zero. In even parity
use the constant term directly.

For fixed $k\ge1$ telescope each determinant
product. Hölder with $k$ factors and (15)
bounds one changed entry in $L^k$ by
$C_{k,K}\beta^{-1/60}$ and every remaining
one by $C_{k,K}$ on the fixed support $K$.
Multiplication by $H$ costs $\|H\|_\infty$.
For joint $C^1$ tests use the pairing diagonals
and the Lipschitz replacement estimate of
External sources §3. The surviving expectation
of $H$ belongs to its own sector. The equation
does not calibrate an interacting external
hierarchy, a physical condensate or the relative
weights of the backgrounds. The physical
vacuum always uses the original trivial
background with all saturations.

## 5. Checks

I checked the Git pins and the external
sources against packet heads
**67aea1b299a523e7915c2d114ba5f2188f0dc623**
and **3bf0f32190306a4e27fc1fea2c0d90853a5b9426**
for the primary and integrated sheet results
respectively. Both external checks,
[check_flux.py](../overlap_d11_nonexact_center_flux_20261226/check_flux.py)
and [check_sheet.py](../overlap_d11_nonexact_center_flux_20261226/sheet/check_sheet.py),
reproduced their stored JSON byte for byte.

Independent exact calculations gave binary
Betti numbers $(1,4,6,4,1)$ on both $2^4$
and $3^4$ tori, with every wrap label checked
at each base site. Further checks covered
34,852 parity-compatible chiral counts,
5,914 determinant permutations through
$k=7$, 19,200 tile choices and 4,675 sites
in translated two-point mark examples.
These are finite checks of the arguments.
No grade or formal verification is asserted.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 27 December 2026 UTC.
