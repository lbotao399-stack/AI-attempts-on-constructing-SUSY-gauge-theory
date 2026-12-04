# Full temporal-orbit spin and the signed gauge integral at period 48

Wilson–Majorana B08.3.3, [issue 107][issue], input [f94a4938][input]. At $N=48$, $m=-1/2592$, use the original clover and signed partition $Z_N$. At physical separation 16, the complete time average on parent 3 obeys the following bounds after summing the fundamental lifts with their Wilson weights at $\beta=4\log48$. Here $P$ and $\widehat\delta$ in the table use the conditional one-field vacuum normalization on each independent history.

| Source origins | $10^{18}P$ | $10^{18}\widehat\delta$ |
|---|---:|---:|
| $0,6,\ldots,42$ | $[197655,197681]$ | $[-241574,-241505]$ |
| All 48 | $[4006,4033]$ | $[-168301,-168246]$ |

For every origin the exact replay recomputes each direct row against the ordered clover planes at the physical stencil. It also checks intersection of both coordinates in all $48\cdot47\cdot2\cdot4=18048$ complex endpoint reversals. Twenty-seven origins came from the ten primary jobs before timeout, seven from companion steps in those allocations and six from completed retries. The original eight complete the orbit. The identical field digest throughout is fdc9cfcedaff8c1031218f75db23fcb6fed52cd47e15a8da42bbafe9c5dd27fa. The earlier independent three-clock archive overlaps at all $48\cdot3\cdot2\cdot4=1152$ complex entries. [Full receipts](ward_matched_parent_orbit48.json.xz) · [Exact replay](check_ward_parent_and_chains48.py) · [Independent native-stencil comparison](ward_matched_large_clocks.md)

## A positive lower bound on the complementary signed spin integral

Write $p_-(16;U)$ for the real full-clover negative-spin reading on the field $U$, averaged over all temporal origins. The four ordered electric and magnetic terms in this sum give, on the representative,
$$
 10^{10}p_-(16;U)\in[-3119,-3117].
$$
Take $\eta=2^{-49}$. On the product of fundamental link balls of quaternion chord $\eta$ about the normalized stored field, the massless Hermitian-part floor exceeds $1/100-8\eta$. The inverse at the indicated mass has norm below 106. Its Pfaffian stays positive by varying the mass to positive mass within this gap. On every temporal origin the [clover continuity bound][continuity] gives
$$
 |p_-(16;U')-p_-(16;U)|\le
 4\eta(2\cdot48\cdot12\cdot106+12^2\cdot8\cdot106^2).
$$
The normalized endpoint vectors have norm at most 12 and change by at most $48\eta$. The Wilson stencil changes by at most $8\eta$; insert the resolvent identity between the two endpoints.

The perturbation changes each plaquette half-trace by at most $4\eta$. The stored redistribution bounds the [price of any closed center sheet][center] per face below by $35973/65536-1/250-4\eta$. Thus $q=1/240000$ still bounds 80 times the per-face weight. At $V=48^4$ the defect probability is at most $A/(1-A)$, where $A=6Vq^6/[80(1-q)]$. A defect changes the reading by at most $2\cdot4\cdot12^2\cdot106$ on this ball. Combining the three rational bounds gives a conditional Wilson-weighted mean strictly below $-1/5000000$ on each adjoint field in the ball, including every fundamental lift.

Let $\mathcal A$ be its saturation under local gauge transformations, center changes of individual links and lattice translations. Gauge covariance, the spatial sum and the complete temporal average preserve this statement on the saturation. The Pfaffian depends only on the adjoint links. Its magnitude on $\mathcal A$ is at least $106^{-6V}$ since the $12V$ Wilson singular values exceed $1/106$. On the full space the magnitude is at most $8^{6V}$ by the Wilson norm bound. With probability Haar on each link, the physical $Z_N$ is positive and at most $8^{6V}$.

To bound the signed mass of $\mathcal A$ below, fix a spanning tree rooted at one site. Successive Haar changes of variables bring its $V-1$ links to the anchor values and leave $3V+1$ independent Haar links off the tree. Restrict each of the latter to its single representative ball. Its Haar measure is $b_\eta=(\alpha-\sin(2\alpha)/2)/\pi$, $\alpha=2\arcsin(\eta/2)$. From $\sin u\ge2u/\pi$ on this cap, $b_\eta\ge8\eta^3/(3\pi^3)>2^{-151}$. On these representatives the action per site is below
$$
 6-\frac{1984045438193}{65536 V}+\frac6{250}+24\eta<\frac13 .
$$
The numerator is the exact integer sum from the half-trace scan. In the original signed normalization the mass of $\mathcal A$ therefore exceeds
$$
 b_\eta^{3V+1}\,48^{-4V/3}\,848^{-6V}>2^{-521V-151}.
$$
The sign of the Pfaffian allows this restriction to one lift for the mass bound. The preceding conditional spin bound uses all lifts.

In the complete original measure thermal positivity gives a nonnegative integrated $p_-(16)$. On $\mathcal A$ its signed integral is strictly negative. Writing $E$ for the plaquette action and $p_m$ for the oriented Pfaffian, subtraction gives the unconditional finite-cutoff estimate
$$
 \frac{1}{Z_N}\int_{\mathcal A^c}e^{-\beta E(U)}p_m(U)p_-(16;U)\,dU
 > 2^{-2765684910}.
$$
The right side uses $5000000<2^{23}$. This is one spin reading on one cutoff. The sign of the two-history physical Ward numerator still requires its other columns and their signed gauge averages.

## Gauge coupling in the short chains

The original parent generation selected $\beta=4\log N$. The seven-step continuations at periods 42 and 48, and the four-step period-48 continuations below, used the input helper's default $\beta=4\log36$. All saved continuation filenames encode this value as 14.334076. On the three negative-mass period-48 starts the seven longer proposals had zero acceptances. With four proposals of length $0.06$ and seeds $4624800,4624801,4624803$, the respective acceptances were $3,2,3$. Each post-run link-payload digest differs from its starting digest. Both the proposal length and the seed changed.

At origins $0,12,24,36$ on each shorter-chain field the original sea and valence masses agree. The table includes the Wilson-weighted center sum at the **generation coupling** $4\log36$, using $q=1/32000$ and the three redistribution floors $47316,38533,34861$ in units of $1/65536$.

| Fields and history choice | $10^{18}P$ | $10^{18}\widehat\delta$ |
|---|---:|---:|
| 0 | $[6808,6823]$ | $[-28511,-28490]$ |
| 1 | $[-68288,-68251]$ | $[254923,255017]$ |
| 3 | $[-241622,-241592]$ | $[-691356,-691289]$ |
| Three equally weighted fields, distinct ordered pairs | $[-10140,-10113]$ | $[-78158,-78097]$ |
| Three equally weighted fields, independent draws with replacement | $[-40438,-40411]$ | $[-103766,-103705]$ |

The last row uses the product of the two empirical single-history means. Equilibrium and signed-vacuum sampling errors for the three chains remain open. [Short-chain receipts](ward_short_trajectories48.json.xz)

## Short chains at the target coupling

Repeat from the same three parents, with the same seeds, masses and four proposals, using $\beta=4\log48$ in both generation and center integration. The input files and the gauge monomial log agree on all three runs. All twelve proposals were accepted. The target-coupling redistribution floors were $50533,41740,35399$ in units of $1/65536$. At the two antipodal origins $0,24$, including all fundamental lifts with $q=1/100000$, the undivided empirical products give the following enclosures in the field-normalized units used above.

| Field or product measure | $10^{18}P$ | $10^{18}\widehat\delta$ |
|---|---:|---:|
| 0 | $[115507,115563]$ | $[189230,189281]$ |
| 1 | $[-95353,-95310]$ | $[-1076253,-1076166]$ |
| 3 | $[-545750,-545687]$ | $[-1726744,-1726565]$ |
| Six distinct ordered pairs | $[48270,48324]$ | $[-843709,-843604]$ |
| Nine ordered pairs with replacement | $[-26220,-26166]$ | $[-852891,-852786]$ |

The opposite signs in the last two rows come from changing the pair weights on the same data. All fields, origins and midpoint reversals are checked against the raw complex intervals. The [positive-spin certificate](ward_target_spin48.md) treats the reflection-projected data. Equilibrium and the signed gauge average on the full lattice remain open. [Target-coupling receipts](ward_target_trajectories48.json.xz) · [Replay](check_ward_target_trajectories48.py)

Li Botao, human operator. OpenAI Codex, calculations. Internal OpenAI Codex reviewer scope_review independently decoded the complete orbit and checked all endpoint reversals and the separate native archive, and independently verified the target-coupling table. Internal OpenAI Codex reviewer transfer_review checked the clover, center and Haar bounds, the gauge-tree reduction and the scope of the signed complement.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/f94a4938
[continuity]: rhmc_ward_valence_curve.md#the-original-sea-inside-each-measured-neighborhood
[center]: rhmc_ward_continued_fields.md#computations
