# Independent review of path counts at nested widths

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 28 December 2026 UTC.

**Accept [Count (1)–(6)](overlap_local_ward_count_dec28.md)
under its cited hypotheses**, working-tree blob
**6fe99629fe49e47eff333bb7e856a4a6966047c8**.
I checked [LocalRead](overlap_local_ward_readings_dec28.md)
**e90368c5a4c856c79242d5b5336c6ac79f386690**,
[Distance](overlap_local_ward_distance_dec28.md)
**e2ebc0a658ad29f2ec5db2085a10679af877c004**,
the other 18 local pins against main
**3854b445723dc42df7d2602ccdbc5ff6c3feaca7**
and November PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, smooth collar,
trivial imposed center, zero angle, positive exponent,
fixed orientation, all saturations and original single
denominator. Keep the fixed period and output level,
prescribed paths, common lift and anchor margins.

## Budgets and rotations

For a constant-cell datum $f_h(X)$ the norm of the root
weight in (1) is $(ah)^2\|f_h(X)\|$ by Family (3).
The noiseless within-cell supremum enters its corresponding
weight. For each width $h$ a disjoint cell of side $h$
contributes
$$
                 h^4 |w_{h,X}|^2 h^{-4}=|w_{h,X}|^2
$$
to the squared envelope before the ordinary $\sqrt a$.
Thus the norm after adding widths costs at most the square
root of their number. Two envelopes at a scalar site use
counting Cauchy–Schwarz. The common birth weights obey
$$
  \frac a2(\min(h,h')-1)\le\frac12\sqrt{ah}\sqrt{ah'} .
$$
Giving one square root to each factor uses exactly
the second budget of Family (3) for noisy rows. This
keeps the given noise separate when testing the fine
part by deterministic profiles. The tree paths are
those of Schedule. The use of Profiles (2) concerns
their data. A general monotone path with unrestricted
run count would require another estimate.

For fixed scalar sites a ray or tree carries a single
adjoint at its root after the terminal rotation cancels.
A local column contracted at its own site is invariant
under this rotation, including the induced transformation
on an output multiplication. Through rotations cancel
in the unsplit products. The invariant test therefore
kills a singleton root away from the polynomial list
of exposed indices. Two weights in a repeated class
cost at most one by counting Cauchy–Schwarz at the
fixed widths, and the other weights cost at most one
each. This argument precedes taking absolute values.

In the comparisons of Endpoint §2 and Networks §4 one
may exclude the extra stencils and first-column windows
termwise by Source §2. This leaves the witness conditions
independent of each summed local position. The original
remaining marginal can thus use Distance (1) after
reassembling all those rows. The comparison never takes
an independent Haar product for a second use of a path.

## Finite counts and ray exceptions

A deleted vertex gives the bound
$h^{-2}\min(h^4,M_0)\le\sqrt{M_0}$.
In a cycle of length $b$ remove the arrow from a
smallest box. For any other width $h$ on that cycle
the free count costs
$h_{\min}^4 h_{\min}^{-2}h^{-2}\le1$. The other $b-1$ targets each cost at most
$C(1+y)^C M_0$. Thus the powers before output gains
are $3/8$ per deletion, $9/4$ for a deleted ray
and $(b+1)/4$ per cycle. The minimum for three
vertices outside a three-cycle is $3/4+3/8=9/8$.
At four vertices the minimum is $5/4$. Beyond that,
$m/4$ suffices. When no ray remains, removal of the
nonaxial representatives precedes a new count with
only polynomially many target ends.

In §3 two displacements exceeding $100aM_0D_*$
ensure long runs on one axis at distinct transverse
lines. The exceptional volume from this requirement
is at most $C(aM_0D_*)^3$. RayWard (3) excludes fixed
parallel lines at cost $C(1+y)^Ca^{5/2}$. A grid may
now depend on the site. Each parallel run can obstruct
at most one of these distinct lines, so even all the
grid runs together miss more than half the middle
steps for sufficiently large cutoffs.

For a second ray to the same site the fixed separation
of anchors excludes matching at equal middle steps.
For one first step $k$, the three transverse slopes at
another step $k'$ have modulus $|k-k'|/M_0$. As in
RayRef the multiplicity after extracting
$(a M_0(1+D_*))^3$ is bounded by
$$
 \sum_{\substack{1\le k'\le M_0,\ k'\ne k\\
                 \mathrm{second\ steps}}}|k-k'|^{-3}
      \le 2\left(1+\int_1^\infty x^{-3}\,dx\right)=3.
$$
Failure requires matches on at least half the middle
steps. Averaging the bound over $k$ and multiplying
by two proves (3) without a factor $M_0$. The cost
for a scalar with one ray and one tree and for a two-cycle with
one grid and one ray is respectively given by the
powers
$$
 2+\frac{9/4-4}{2}=\frac98,\qquad
 \frac52-4+\frac94+\frac12-\frac18=\frac98.
$$
In the latter case the grid site is summed using
its arrow at the chosen ray site. With two rays the
reciprocal test involves just their two positions,
so (4) can first remove a mismatched scalar ray.
RayWard (5) and (6) give respectively $3/4+3/4$
and $3/4+1/2$ on the exceptions. The surviving
common prefix gives the invariant color metric
with divisor three and at most one residual piece.
The two centered slots can now use the even case
of Networks (1), or Distance (1) with local rows.

## Three-cycles and the linear row

With one grid, choose the rays' boxes of full period
and drop the arrow from the grid. With two or more
grids, dropping any one arrow leaves an arrow into
a grid. Either way the cycle gains $1/4$.

With three rays from one anchor every elapsed
length is the one-distance from that anchor.
Each signed difference of source length minus
target length is at most $40D_*$. Their sum
is zero, so each is at least $-80D_*$. The
remaining tail on the target is at most
$80D_*+40D_*=120D_*$. Thus only one full site
count is needed and the power is $15/2-4=7/2$.

Otherwise choose a singleton anchor $Y$. Outside
the small ball and the fixed line exclusions, take
three middle runs on a largest displacement axis.
Each exceeds $D_*$ eventually. If all are obstructed,
two meet the same other ray. The two parameter values
are separated by at least $1/10$. Affine extrapolation
of the orthogonal components in RayWard §2 has
coefficients bounded by ten at either end. Dividing
the exterior-product bound there by the fixed anchor
separation gives one of two tubes of radius $C/M_0$,
independent of both other endpoints. Their total
fine volume is bounded by $C(M_0^{-1}+a)^3$.
Dropping the singleton arrow therefore gives $1+3/4$.

For the absolute linear estimate the smallest
remaining margin is $9/8-1-1/20=3/40$. LocalRead
costs at most $C_\epsilon M^{6/5}a^{4/5-\epsilon}$
with local rows. On the graph without residual rays,
Distance (1) covers local directions even at $m=0$,
and Distance (2) covers the separated singleton.
For $m\ge2$ the parity term in §5 leaves at least
one before the remaining small losses. Limits §3
supplies both the site estimate and the interval
estimate for its extra linear stencils.

I enumerated 50069 witness systems through six
vertices and 7381 feasible cyclic length differences
at $D_*=1$. I checked the two-ray assignments of the
three middle steps for $32\le M_0\le512$ and the
parity powers through $m=128$ in exact arithmetic.
These checks supplement the proof. The acceptance
of (6) is for the stated separated linear insertion.
It does not include direct elementary hits, a full
gauge-equation estimate or a spectral gap.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
