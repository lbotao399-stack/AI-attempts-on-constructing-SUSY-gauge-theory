# Scientific review of one microscopic boundary sequence for compact products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer. My earlier reviews
include Limits, Selection, Slab and Fibers.

**ACCEPT [Boundary (1)–(3)](overlap_diagonal_density_boundary_dec26.md)**
at **84cb6670d58fe6734892478215f38b24dabe0baa**
under the stated assumptions. All eight inputs match
disk and **d122622bf7a073b4c32acd49555277b28877f64f**.
The seven earlier inputs also match main
**29a709ab6e9cd10685fbbfb433c75c18d7d22df0**.

I checked the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955
and (126.22)–(126.25) on pp. 1038–1040. The donor
separates distinct source sites. Internal coincidences
require the adjoint inputs. Retain the massless
adjoint Majorana overlap, periodic SU(2) links,
spin antiperiodic on all axes, trivial center
background and every saturated term with the one
original vacuum denominator.

## 1. Fixed stages

Use the zero-energy-density subsequences of
[Selection §§1–2](overlap_full_action_selection_dec26.md)
**c47c278f5e4a4b6394f08b686e5bd419a4420732**.
The finite-depth vacuum lower bound there has an
onset depending on the period. The good set of
[Sectors Theorem 3](overlap_schedule_sectors_dec26.md)
**6796a9758621aeedf3eb7ae0f3dc992f681d19de**
can be intersected with the support condition of
[Preparation (1)–(5)](overlap_diagonal_density_preparation_dec26.md)
**59f7c62b3400cafc12ae0f1d2e9b168c651ef0bb**
before the compact-set choice of
[Boundary selection §1](np-D12-central-sector-selection-boundary-dec27.md)
**b9eca4d02f930e260e222476bee81e28c995c7cc**.
The resulting $\lambda_*$ and the entire sequence
of $W_j$ precede the interior test. No atom at
$\lambda_*$ is needed.

Use $t_j=3j$ as offered in §1. Each boundary lies
more than $2j$ in time from the stage interior.
For each pair of summands, each exterior field
is its own group. The minimum of the finitely
many positive separations at this stage suffices.
Choose the allowed cell side $\ell=3^k/2$ large
enough for the enlarged boxes and grid offsets.
For the large selected periods $d=3^i$ with
$i\ge k$, the cell count $d/\ell=2\cdot3^{i-k}$
is even. The reflection of the word specifies
its test and order already at the cutoff. The
off-grid reflection need not be positive there.

## 2. Derivative order

By [Products (2), (4)–(5), §§4–5](overlap_schedule_products_dec26.md)
**6e9b4c707fe61b3e652d119cd70eb058fc749b41**
every starting term spanning two separated groups
vanishes, including the scalar subtractions.
This is exact at finite depth once the references
are available. In each group a nonempty sublist
$I$ satisfies, in the notation of Boundary (2),
$$
 4+\sum_{\substack{i\in I\\\mathrm{labels}}}
                \max(0,\Delta_i-4)
 \le 4+p\max(0,\Delta'-4)\le D.
$$
A full-list reference may still require a larger
index through its cardinality. Impose that threshold
separately. The mixed arrays use the evaluated
recursion on the whole interval, without repeated
Taylor operations on the combined tests.

For $m\ge2$ groups met by a mixed entry, its size
is at most $pm\le2p(m-1)$. This is the radius
cost in [Limits (3)–(6)](overlap_schedule_limits_dec26.md)
**6cb1cb6755310124994ad9b99596bf95b2c66336**.
The number of candidate groups per cell affects
the constants. It does not enter the derivative
order. Use (6) at level zero with one occupied cell
and the rest empty. Integration of the normalized
density against the unweighted reference law at
this fixed period costs a finite constant, including
the fixed terminal space. Its extensive bound is
allowed to depend on $d$. Use (8) only after the
cutoff limit to get a constant independent of all
large selected periods at this stage.

In [Translations (5), (7)](overlap_schedule_translations_dec26.md)
**5f988c639db34254db83b538ce41e709b3d2a66e**
the scalar difference is diagonal on each subset
and hence zero across groups. Bound it within a
group by the difference of the averaged and original
connected coefficients. Their partitions use each
profile once. The common translation cell requires
a fixed enlargement only. In the product of the
scalar exponential with the uncorrected polynomial
the remaining slots are bounded by the same grouped
estimate. No independence of the physical draws
is invoked.

The columns of [Short §1](overlap_schedule_short_distance_dec26.md)
**405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**
require at most $\lceil\Delta'\rceil$ extra profile
derivatives. Fourier expansion in the interior
positions alone gives the shell exponent
$$
             (4p-1)+p r_0-r=-3.
$$
The power is summable, with $r$ independent of
all exterior lengths. The signs and coefficients
of the finitely many pairs at fixed $j$ affect
only the constants.

## 3. Two finite nets

For each list and box the unit smooth $C^{r+1}$
ball is totally bounded in $C^r$, by equicontinuity
through order $r$ and compact support. A pointwise
limit inherits the same $C^r$ bound. On the period
tail use a net in this ball of radius
$2^{-j}/(8(1+C_j))$. Once pointwise errors on
the net are below $2^{-j-1}$, the error on the
whole ball is bounded by
$$
        2^{-j-1}+2C_j\frac{2^{-j}}{8(1+C_j)}<2^{-j}.
$$
There are finitely many balls at stage $j$. Impose
their thresholds and strict increase with $d_j>jt_j$.
Only then repeat with $C_{j,d_j}$ for the depth
tail at that period, including the vacuum and
full-list thresholds. The radii may shrink with
$j$. Include the empty test separately.

Every fixed list and box is present at every
sufficiently large stage. Scaling from the ball
then gives the error $2^{1-j}\|\Phi\|_{C^{r+1}}$.
Preparation (4) gives the remaining limit. For
the identity, Preparation (5) bounds the remaining
error by $(2+2^{-j})2^{-j}$. The finite expectation
already tends to one without any second division.

## 4. Checks and scope

I used **git hash-object**, **git rev-parse**, **sed**,
**rg**, **python3** and **python3.13**. Checks for
[Schedule](check_overlap_schedule_dec26.py),
[Short](check_overlap_schedule_short_distance_dec26.py)
and [Sectors](check_overlap_schedule_sectors_dec26.py)
passed. My exact controls included 55,746 sublist
bounds, 553,950 mixed radius bounds and 3,600
reference comparisons. A rational two-limit model
checked 4,800 net cases across 24 stages. In all
300 joint bounds, choosing the depth equal to the
period instead would fail for the model error
growing quadratically in period at fixed depth.

These are finite controls. The analytic inputs and
the two subsequences remain essential. The result
uses additional distant polynomial insertions.
It does not select the sector from empty boundary
data, change the action or give a general joint
cutoff and volume limit. No grade.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 27 December 2026 UTC.
