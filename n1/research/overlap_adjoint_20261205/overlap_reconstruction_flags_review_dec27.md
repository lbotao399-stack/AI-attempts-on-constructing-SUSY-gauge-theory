# Independent review of joint flag tests along one integration history

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Flags (1)–(6)](overlap_reconstruction_flags_dec27.md)
under its stated hypotheses**, working-tree blob
**20425d033cd506c5ce9755a855d68beb6de9c5d3**.
I verified the [Block](overlap_reconstruction_tied_dec27.md)
pin **044669d66363ac6297c56219124327b2c4d32600** against the
revised file, all thirteen other local pins against main
**39c19ddedf180105a3d7aa770bd7a7f7a1dfe9a5** and November PDF
**693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center, zero angle, positive exponent, fixed
orientation, all saturations and one vacuum denominator.

## Boolean multiplication and locality

For the deterministic set $D_r$ at level $r$,
[Startup §1](overlap_occupied_startup_dec24.md) requires the
assigned sets $J$ of an allowed packing to cover the flags
exactly. This requirement includes the contributions bearing
earlier labels. With $z_r^2=z_r$ the factor for any positive
number of hits equals $1-z_r$, since
$$
                (1-z_r)^2=1-2z_r+z_r^2=1-z_r .
$$
Zero hits give one. This proves (3) independently of signs and
of the number of entries. The resulting factor on a history is
$1-z_rF_r$, with $F_r$ the indicator in Flags §1. Evaluating
at one gives the clean event. Taking minus the coefficient of
$z_r$ gives the required failure.

At radius $R\ge1$ a repeated occurrence has reduced weight
$R\le R^2$. The absolute coefficient sum is therefore
submultiplicative, also with all older radii and the ordered
square-zero sources. No product of positive Boolean degrees
has a degree-zero part. The original unmarked recursion stays
fixed. At the level of each connected expansion one may keep
the incident occurrences separate through the absolute bound,
then reduce their Boolean powers. A Boolean coefficient does
not designate a common site for all entries carrying it.
Each occurrence retains its own actual support, and on a
merger one transports an incident anchor as in
[Marks §3](overlap_order_marks_dec26.md). The output total
sum permits this choice. Requiring the whole of $D_r$ in
each support would introduce a spurious diameter cost.

## Two distinct uses of a flag estimate

The new radius is one on multiplication. For the unmarked
packing use the hit estimate of
[Step §2 and the paragraph after (8)](overlap_schedule_step_dec26.md).
The incoming hit at a site includes every assignment containing
that site. With $S_r,x_r,y,\gamma,B$ as in Flags §1,
$$
 \log\!\left(|D_r| C'_j e^{-c'_j S_r^2}\right)
 \le B\log y+\log C'_j-c'_j S_r^2\le-4S_r^{3/2}
$$
for nonempty $D_r$. Indeed $x_r\ge\gamma y$ and Step (3)
bounds both $1/c'_j$ and $C'_j$ at the adjacent steps.
The empty set adds zero. Previously marked packing entries
are only bounded in value. Their added cost at radius one
is at most their old cost.

For the outgoing coefficient containing the new $z_r$,
there must be an incoming packing occurrence with a nonempty
assigned set. Keep an incident nondefault plaquette before
dropping the constraints. [Components (3)](overlap_occupied_components_dec24.md)
and [Integration §§2–4](overlap_order_integration_dec26.md)
give one spare fraction of the seed rate on the product
containing it. The hard links remain held. The ordinary
reduced rates still pay for every other factor and for the
joined changes of reference. One can follow the reserved
gain through the connected logarithm, an excluded cluster
or a forced term in the restoration, and the short scalar
extraction. Neither a repeated Boolean hit nor a companion
on the same seed earns a second gain. This argument is
needed even when the coefficient entering (3) was an
arbitrary small admissible perturbation of the packing.

## Total norm and the difference estimate

Read $U$ in (5) as the full cost of the incoming increments,
including regular entries of exterior degree zero, excluding
only the already extracted scalar exponent. Keep the
predicates and the singlet and short-zero hypotheses of
[Local §1](overlap_division_local_dec24.md) with the prescribed
external source parity. The linear estimates of
[Restricted orders §2](overlap_joint_schedule_local_dec26.md)
use weights three and $7/2$ for even and odd parity.
The total sum contains the input root already, with no count
of its siblings. The nonprincipal and higher terms use the
hit at exponent one bounded by the same total sum at two.

For $q+1$ incoming marked occurrences the exponential
divisor is taken before reducing any coefficient variables.
Telescoping a difference and identifying an occurrence
supplying the seed require at most $(q+1)^2\le4^q$ choices.
Root the joined contribution at the difference even if
the reserved gain belongs to another vertex. With $U'$
as in Flags (5), the resulting nonlinear ratio is bounded
after enlargement of the polynomial $p_{r-1}$ by
$$
 \sum_{\substack{q\ge1\\\mathrm{additional\ occurrences}}}
           (p_{r-1}U')^q
 =\frac{p_{r-1}U'}{1-p_{r-1}U'} .
$$
For $U'\le x_r^{-1/4}$ this tends uniformly to zero on
the late steps by Step (4). The extra factor on the new
Boolean coefficient obeys
$p_{r-1} e^{-c''_j S_r^2}/(1-p_{r-1}U')\le e^{-3 S_r^{3/2}}$ after delay.
This uses a seed only on the step of its actual insertion.

Now increase just the new radius to $\exp(2S_r^{3/2})$.
The first and second lines of (5) give
$$
  (1/16+e^{-S_r^{3/2}})(2U+e^{-4S_r^{3/2}})
       \le U/2+e^{-4S_r^{3/2}} .
$$
For a difference of input cost $\eta$, the unmarked
addition cancels. The corresponding upper bound is
$2(1/16+e^{-S_r^{3/2}})\eta\le\eta/2$.
Earlier extracted scalars are carried outside unchanged.
The number of steps is at most $(3\pi^2/11)(y-x)/\log 3$.
On the inspected range the sum of all additions is bounded by
$$
  \frac{3\pi^2(y-x)}{11\log3}
          \exp\{-4\exp(3(\log\log(\gamma y))^2/2)\}.
$$
This is smaller than every fixed inverse power of $y$ for
sufficiently large $y$. It keeps the induction within the
required smallness domain also on the uninspected steps.
The extracted costs and differences sum geometrically.

At fixed output $t$ and period $d$,
[Reflection §4](overlap_schedule_reflection_dec26.md)
bounds the unmarked restoration and division. In a difference
one telescopes the regular exponential, disjoint packing and
scalar exponential with a single changed occurrence. At each
required failure the coefficient costs the reciprocal radius.
The clean evaluation has norm at most one. This proves the
signed estimate (2) for the measure after integrating the
finer draws. It does not give the same bound on total
variation before those integrations.

## Recovering (1)

Use the one-label-per-pair option of Flags §4 at arbitrary
positions. A single connected cover of widely separated
positions could have unbounded cost. For bounded lists the
initial radius $y^{-4}$ per pair and the first push in
[Retained §2](overlap_joint_schedule_variation_dec26.md)
give total cost at most $y^{-2}$ by Step (3)–(4).
The first possible inspection is at $N-1$. On each original
history the two complete readings are nonnegative before
the bounds and the fixed color can be enlarged to its
singlet sum. Apply (2) separately to these signed integrals.
Cauchy–Schwarz uses the same product of indicators in both
factors. Their square roots restore the full exponential
in (1). Only a fixed power of $y$ and the bounded number
of paired assignments remain.

For an interval of length $c y$ in $\log m_r$, the two end
jumps are bounded by Step (3), and each $\log L_r$ is
at most $\log(1+\log\log y)/10$ there. The stated lower
bound on the level count follows. The ratio of
$S_r^{3/2}$ to $1+\log(1+\log\log y)$ tends uniformly to
infinity on that range. Since $\log M=(3\pi^2/11)(y-x)$,
the asserted decay against every fixed $M^{-A}$ follows.

I checked 4,096 Boolean coefficient and clean evaluations
with zero through three hits on each of four levels, including
the weighted norm inequalities. On a separate rational
two-state history with eight levels I checked 1,536 signed
and difference coefficients against direct enumeration.
These checks concern the algebra. The analytic conclusion
uses the cited estimates for deterministic tests and the
specified signed domain. It supplies no independence of
failures across levels and no spectral gap by itself.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
