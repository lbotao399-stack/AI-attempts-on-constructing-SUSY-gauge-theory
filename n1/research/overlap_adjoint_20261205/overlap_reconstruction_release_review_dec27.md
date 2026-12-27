# Independent review of a Ward row with growing microscopic windows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Release (1)–(7)](overlap_reconstruction_release_dec27.md)
under its cited hypotheses**, working-tree blob
**11b7924b4e19107648f7b350fa9fd15cd46f6103**.
I checked the 25 local pins against Mixed, Flags, Block and
main **39c19ddedf180105a3d7aa770bd7a7f7a1dfe9a5**, and November
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.
I also reviewed those three working-tree inputs.

Use the selected massless adjoint SU(2) Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, smooth collar,
trivial center, zero angle, positive exponent, fixed orientation,
all saturations and one vacuum denominator.

## The ancestor and the pure row

[Breaking (3)–(5)](overlap_schedule_breaking_dec26.md) assigns
each site to its actual parent. The profile stays at the original
site. All children must be included before choosing the ancestor.
For $H_r=M/m_r$ the unread decay $H_r^{-3/2+1/10}$ relative
to the column bound $H_r^{-1/2}$ gives the summable ratio
$3^{-9/10}$. Transport (1) costs its exponential once on each
remaining interval. After the normalization of Force §2,
$M^{1/2}H_r^{-1/2}=m_r^{1/2}$. For the opposite charge
Breaking (16a) and Support (5) give
$$
 M^{1/2}M^{-2+1/10}H_r^{1/2+1/10}\le M^{-4/5}.
$$
This uses the full signed root test, both linear terms and
the cubic term of the differentiated overlap. The reserve for
the output cover can be imposed on the last push to $r$.

## What the replacement removes

A gauge singlet permits the slice change before splitting the
colors. A radius-$y^B$ box has at most $C(1+y^B)^4$ arguments
up to the tree enlargement. Hold the union of non-tree arguments
once, including repetitions. In Local §2 the Jacobians cancel
on this set and six derivatives of the density give Gaussian
degree at most twelve. The box, branch and cover costs fit in
$\exp(C y^{P-1})$ for sufficiently large fixed $P$. The chain
cost uses a cover along the chain. The face derivative remains
with its weight. No derivative of the Borel function is used.

In the original word an interchange of odd operators retains
the minus sign and the ordered contraction. Any such contraction
between two insertions joins their supports, also when it deletes
both slots. Only disjoint components commute with their sources.
Consequently the regular action on the left after removing joint
terms keeps the permutation sign for the prescribed exterior
order. The projected excitations anticommute.

A joint term or newly extracted joint number costs the reserve
on at least $cT/b_N$ balls. The clean test kills every packing
entry whose assignment meets $D_s$. Every remaining pure
exceptional group entry reaches outside the radius $R$ from
its anchor and costs the reserve on at least $cR/b_s$ balls.
The Lipschitz estimate of Flags (2) applies to the entire
exponential and packing with the original predicates. For
$T=\exp(y^\tau)$, $R=\lceil y^K\rceil$ and $K>P+3$,
$$
 e^{(1+|I|)y^P}\big(y e^{-cT/b_N}+e^{-cR/b_s}\big)
 \le C e^{-y^2}.
$$
The comparison is after finer integration. At fixed links
and tags the pure regular operator acts linearly on the
conditional ket, including a zero empty coefficient.

## Counting and scope

The centered descendant distance is at least the parent
distance times the block side minus that side plus one.
Eligibility persists. At each first clean site the multiplier
is common to every descendant, so the order of summation
required in (2) is available. For window parity $p$ the
power $1/2-7(1-p)/5$ in (6) is $-9/10$ or $1/2$.
The preceding failure pays $L_{l+1}^4$ by (7).
The last failed step uses the microscopic argument beginning
at $N-1$, with the untested endpoint when $r=N$.
The single changed face and chain tails of Force §2 absorb
the full site count. For the measured comparison return to the
original fine expression. Graph (2) then has a fixed number
of windows, radii below $a^{-1/100}$ and polynomial cost.
Endpoint rotations apply to the full gauge-covariant sum.

I checked 93,150 centered periodic distance inequalities in
one coordinate and 16,383 binary first-clean partitions.
The maximum metric uses the coordinate attaining the parent
distance. These checks do not certify the analytic bounds.
The conclusion fixes the period, output level and number of
singlet windows. It does not supply all four clauses of E07.2,
a continuum curvature identification or a spectral gap.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
