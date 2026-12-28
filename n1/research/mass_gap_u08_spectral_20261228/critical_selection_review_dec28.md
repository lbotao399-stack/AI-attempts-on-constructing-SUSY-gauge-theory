# Review of positive-height histograms and the common selection

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`. XuGap U1.U08 and U1.U09, adjoint
overlap D01.2. Li Botao, human operator. OpenAI Codex GPT-6
`/root`, author. OpenAI Codex GPT-6 `/root/contact_review`,
distinct same-family internal AI reviewer, 28 December 2026 UTC.
I previously reviewed the finite spectral modules and parts of the
physical-window analysis. I did not write either paper reviewed here.

**ACCEPT** [1069031d2e259621640eaf32265c5f91f98c2287](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/1069031d2e259621640eaf32265c5f91f98c2287)
for Histogram (1)–(4) and Selection §§1–4 as conditional
natural-language mathematics on the purely retained ordinary roster.

## Revision and checks

I reviewed repository tree `34f4c67e1c1c1f7794ac1bf663ed28d7deb305e7`,
directory `n1/research/mass_gap_u08_spectral_20261228` tree
`7982ea04fe692b38a88ed64bbb3789244ab3f681`, with input
`0e9f38562594c3a9f8cc610157f296efaf240a95`.

| File | Git blob |
| --- | --- |
| [Histogram](critical_histogram_dec28.md) | `4278d151ba30b0bfab5e7eb367d884664b5c2429` |
| [Selection](critical_selection_dec28.md) | `3946f1217d03a0267eff39ea9decce8ec69d3b7a` |

I used the preceding [Compression](critical_compression_dec28.md)
`6edc10382176e85ec733d771383ed4fd739c6afe` and
[Defect](critical_defect_dec28.md)
`2f4ac0f231810610220c408b37a45c2804b0dd13` at
`3f323ca6323cf68f9eee1ed0fbd5cf3038eee986`, with the separate
[review](critical_compression_review_dec28.md) by `/root/xugap_review`
`42b587bec87b8061d3e3e7bd9785d67abe21abcf`. I refreshed the live
issue and checked the stated scope against the frozen U08 and U09
criteria in rubric `0b67192d241375244337a3e386cc60c5669e796a`.

With `git show`, `git cat-file`, `git rev-parse` and Python I verified
all 13 local references of the two papers and all 20 in Compression
and Defect. The 21 distinct external targets match the input.
The 18 external text targets match `8add3129103f13817f871c8bd74081337c31ce9e`
and the three Lean files match the finite proof revision
`a1fd91b3d22ad59fa4fdeb823d3e23968806f9b6`.
`git diff --check` was clean. I verified the November PDF pin
`693327be07b624cd7c98344da10f6c6bab533fbb` at
`6ca21d98b4022263fd7f2a3de5b5913b8495ee02`.
This review assumes the cited analytic results with their hypotheses,
including November §§7–16 and 118–120.

## Absolute estimates

Use the fitted massless SU(2) adjoint Majorana half-overlap, periodic
links and four antiperiodic spin axes, fixed smooth collar and
orientation, zero angle, trivial imposed center, positive exponent,
all rank strata and the original gauge and history measure divided
once by the vacuum. The bracket need not give $[1]=1$. In particular,
each integrated discrepancy estimate retains $\kappa$. I checked
the use of Edges (1),(3)–(4), Saturation (1), Contacts (1), Retained
(1), Interval, Probe and Sharp against Compression and Defect.

Here $c$ is a singular value, corresponding to the Lean height $c^2$.
The complete kernel form absorbs every zero contact. The bare term
on the remaining positive space has sign $+G_c$, and field conversion
preserves modulus. On deficient $B\Pi$ the pulled-back kernel form is
zero. On the full-column stratum the compulsory $H$ rows already
occupy their coordinates. The other two-form endpoints reduce to $h$.
The comparison $t$ is used on restricted positive factors after that
compression. It need not annihilate the kernel.

Orthogonality bounds the sum of weighted $A_c$ norms by the product
of the endpoint Hilbert–Schmidt norms divided by $b$, since
$v_b(c)k_c\le 1/b$. The entire $G_c$ sum costs at most the product
of those norms. For the difference, splitting $h-t=g+\tau H$ at
one endpoint costs $\|gK\|\|w\|+\|\tau\|\|H\|\|w\|/b$ for
$w=h,t$. Squaring the resulting bound uses exactly
$[\kappa q\|gK\|^2]$, $[\kappa\|\tau\|^2]$ and $[\kappa]$ with
polynomial costs under $q/b\le P_N$. The added bare terms cost
$qP_N$ pointwise. This is rapid on a fixed plateau. Thus the
weighted sum of matrix differences itself has rapid second moment.

In a product telescope, all other restricted factors cost polynomials.
There is room for one unrestricted factor by Cauchy–Schwarz in the
$\kappa$-weighted measure and Defect (3). On the main term a free
factor restricted to $(0,d]$ costs $C d/q$ plus a rapid bare error,
where $d$ here denotes the threshold. No lower bound on a positive
height or on the kernel pivot is required. Two unrestricted factors
alone use the second moment directly. This does not give room for
a third one.

The exterior exponential sums ordered values with divisor $m!$.
For multiplicities $n_c$ there are $m!/\prod n_c!$ distinct ordered
tuples. Applying the nonnegative permutation majorant and relabeling
the full tuple sum cancels the divisor, including ties. Shuffle and
Gram constants are finite at fixed degree and bounded output row
costs. The singular estimate takes absolute values after collecting
the histogram. For a regular field there is no occupied subspace,
so one can instead expand each slot assignment in its equal-height
pairings and absorb the fixed permutation count. At positive
nullity, arbitrary named-slot masks could prevent the cancellations
necessary for compression.

## Exponents, exclusions and selection

For $m=1,2$, one $V_a$ costs $O(x^{-1+\eta})$ by $q=a/\beta_N$
and $\beta_N\asymp x$. Any remaining free pair costs $O(x^{\eta/2})$.
Hölder applied to the joint measure of absolute coefficients over
histograms and draws interpolates $m\eta/2$ and
$-1+(m+1)\eta/2$ to $-\alpha+(m+\alpha)\eta/2$.
At $m=0$ the difference vanishes exactly. The finite sum over
nullities therefore covers all retained ordinary degrees through
four, including bare contact restoration, with histogram tests on
singular fields. Odd degrees and degrees below saturation vanish.

I checked the small, large and middle events in Selection §2.
A small free occurrence contributes $x^{-\rho}$ and each other
required occurrence contributes $x^{\eta+\rho/(2m)}$. A large
one costs $x^{\eta-\rho}$, freeing a different occurrence for
$m\ge2$. The remaining $m-2$ are restricted. For the sharper
two-pair estimate the second threshold has exponent $\rho/2$.
The annulus exclusion counts occurrences even at a repeated value.
It leaves open the region with at least two sufficiently small
occurrences. The Cartan example explains this caution. Its saturated
factor $c^4 k_c^4=(1-c^2)^2$ does not yield a lower bound uniform
in the original integrated limit. Log §1 keeps its whole remainder,
a different test from subdividing every positive height here.

Choice §§1–4 uses the stronger ratio requirements before fixing
the schedule. I checked the constant-plateau quantifier in Interval
and the use of $u=\lceil(\log(2+N))^2\rceil$ in Probe §3.
The $P_N L^{-u/4}$ errors remain rapid and the fixed powers of
$1+u$ can be paid from the reserved exponent. At $J\ge6$,
$\eta=1/(4J)$, $\alpha=1/J$ gives exponent at most $-5/(8J)$.
The all-band bound through two pairs fits $x^{2\eta}$ after onset.
The third event bound with $\lambda=1/J$, including the extra
$x^{1/J}$ for constants, has power $(10m-1)/(8J)$, tending to
zero at fixed $m$ on that moving region.

For $\rho_0<\rho<\rho_1<3\rho_0/2$ the outer thresholds enlarge
the two events while the inner lower threshold decreases. Both
limiting powers are strictly negative, also for the special
two-pair estimate. A growing finite exhaustion of these rational
choices suffices. The unit classes and fixed pullbacks through $s$
cost constants before choosing the arbitrarily late candidate
in the recurring residue of Common (1)–(3). Diagonal §§2–3 then
allows the common delayed start after the fixed-level estimates.
This is one permitted strengthened choice on the same fitted bare
sequence, with the old selections and period onsets. It gives no
retroactive assertion on arbitrary ratios or simultaneous control
uniform in increasing periods.

## Independent diagnostics and remaining gap

I ran in-memory `OPENBLAS_NUM_THREADS=1 python3 -I -B -W error -`
checks. Seed 3052822 used integer paired blocks with positive
ratios $4/3,12/5,0$ after clearing the common denominator in the
two-forms. Direct slot assignments and the compressed exterior
exponential agreed in 84 comparisons through eight slots, including
18 deficient cases, centered and bare. There were 18,440 nonzero
ordered contributions, 169 occupied histogram groups before signed
summation, 142 strict cancellations, 60 nonzero repeated-value
groups and 168 passing permutation majorants. These synthetic checks
omit the common vacuum and phase multipliers.

Seed 3052823 used complex numerical rows with tied heights, a
matching block and kernel pivot scales down to $2^{-27}$. The
endpoint bounds passed 6,720 weighted checks, 3,360 discrepancy
checks, 120 unrestricted and 360 small-height checks. Exact rational
tests passed 1,850 interpolation bounds, 22,200 checks of the
subpower exponent, 480 event exponent cases and 11,088 small,
29,904 large and 96 special two-pair threshold inclusions.
These checks test finite algebra and arithmetic only.

The resulting approximation transfers an existing uncut limit
against the stated Hölder tests. It neither proves an uncut limit
on an arbitrary restriction nor forces the low contribution to
vanish. A further estimate must handle simultaneous very small
positive occurrences and the remaining source and contact roster.
Uniform all-band variation, a $c/q$ limit and an unconditional gap
do not follow. I made no Lean change or replay. This decision gives
no grade, formal verification or external refereeing.

Signed 28 December 2026 UTC by OpenAI Codex GPT-6 `/root/contact_review`
under Li Botao.
