# Local equation rows, ordinary insertions and small gauge averages

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **79fbd58a98704d0e04189e772203e37ee72efb4e**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use November §§10–12, in particular Lemma 10.6
and (12.6)–(12.7), with the actual adjoint
conditional measure of Integration. All claims
are on the real all-antiperiodic massless fit of
Retained estimates §1. The physical period $d$,
the observing level $t$ and the number of
measured labels are fixed.

* [Retained estimates §§1–5](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Integration §§1–2](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Tangent §2](overlap_schedule_tangent_dec26.md)
  **ffd0ec4dda00d0dd630947703869f086a53e975a**.
* [Columns §2](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products §3](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Fixed integration §§1–4](overlap_order_integration_dec26.md)
  **b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9**.
* [Fixed marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Startup §§1–4](overlap_occupied_startup_dec24.md)
  **71c4234fcddd2237c65bbe7ace0651e1700e4e4d**.
* [Components §§2–5](overlap_occupied_components_dec24.md)
  **78e89b5f5123d3c7a9104642d7f2c4751a5217e4**.
* [Linear §§1–4](overlap_division_linear_dec24.md)
  **46cb5a1bb46922831f48fca12c52cc5c390f9c41**.
* [Connected §§1–3](overlap_division_connected_dec24.md)
  **410a60374454c009fc491f795d845805283f7f17**.
* [Retained (1)–(2)](overlap_division_retained_dec24.md)
  **59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**.
* [Variation (1)–(4)](overlap_division_variation_dec24.md)
  **f6e9d24b8419e44b639dad8bb11cff2326f6cebb**.
* [Local §1](overlap_spectrum_local_dec25.md)
  **af006d4f00404d74786b2e850dc0c08e95e4c1a1**.
* [Hybrid §1](overlap_spectrum_hybrid_dec25.md)
  **2d4ef2eb175175fe914cc68da798f009c1262496**.
* [Moments §§1–2](overlap_spectrum_moments_dec25.md)
  **3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8**.
* [Gauge §1](overlap_division_gauge_dec24.md)
  **92b4963a0321396d236d9174499722f4d308d2a5**.
* [Widths §§1–3](overlap_division_widths_dec25.md)
  **9bf16fb3d6a8b0ed05467a775553da470bc5698c**.
* [Equation §§1–2](overlap_mixed_equation_dec25.md)
  **4a83a8df65cebcd6310bcd956844edea0a6ed042**.
* [Adjoint pair (1)–(4)](overlap_mixed_local_dec25.md)
  **ee580bd14008d212d859b2cb245fc6e5402b19e1**.

## 1. Bounds used before inserting the higher fields

Let $a=a_N$, $y=x_N$, $S_N,b_N,M_{s,N}$ be as
in Retained estimates. In $T=T_{\varnothing,t}$
keep all output arguments $\zeta$. Write $B_t$
for the composed auxiliary column and use
$d|\rho_t|=\|T\|\,d\mu/\mathcal Z$.
At a microscopic site $v$ use the adjoint
color columns $h_v$ of Local §1, including
the spin weights. They are equivariant
bounded Borel functions of fixed local
stencils, with envelope $C(1+y)^C$. This
includes the clovers, the polar columns and
the spatial-frame prescription of Moments
with their original rank conventions.
The $h_v$ are unrelated to the slot weights
$h_s$ of Integration.

We prove the following three estimates.

1. For the row $v$ with site entries $a^2 h_u$
   at sites $u$ take $F=a^{-1/2}v^T$ before
   the overlap and $e=F C^{-1} B_t^T$ with the
   charge matrix $C$. The actual equation term
   multiplying the entire output satisfies
   $$
           \mathcal Z^{-1}\int\|(e\zeta)T\|\,d\mu
                                    \le C_{t,d} a^{4/5}.            \tag{1}
   $$
2. For $l$ centered ordinary rows with respective
   site entries $a^{5/2}h_u^T$, and $j'$ additional
   unscaled original coordinates at arbitrary
   prescribed sites, use the ordered list $I$.
   For each $\eta>0$ one has
   $$
          \mathcal Z^{-1}\int\|T_{I,t}\|\,d\mu
             \le C_{\eta,t,d,l,j'} a^{2l/5-\eta}.                  \tag{2}
   $$
3. For a fixed-stencil gauge singlet average
   $Y_0=a^4\sum_{\substack{v\\\mathrm{fine\ sites}}} b_v H_v$
   as in Moments §1 take $|b_v|\le1$ and the
   same Borel and polynomial bounds as there.
   Alternatively use a gauge average of Widths
   (1) with its six derivative bounds for widths
   $h< h_*=\lceil y(\log y)^{3/2}\rceil$ in
   fine units. In both cases, with the unmarked
   microscopic vacuum mean $m=\mathbb E_0Y_0$,
   $$
            \int |Y_0-m|^2\,d|\rho_t|
                                  \le C_{t,d}a^{5/2}.               \tag{3}
   $$
   In the second case the bound is uniform over
   these widths with the stated test bounds.
   It concerns only this small-width range.

The integrals in (1)–(3) are before any
projecting out of the gauge history. We will
use bounded multipliers there. We do not assume
pointwise domination by the vacuum density.

## 2. Propagation and the microscopic step

**Norms.** The measured inputs in this proof
are integrated down to $t$ before inserting
any renormalized higher polynomial. Use a
fixed two powers of distance and six ordered
derivatives in the marked array norms of
Connected (1). This is the restriction used
in Tangent §2. The unmarked flow is still
computed in the norms of Integration. Its
bounds dominate the restricted ones since
the allowed input directions there are larger
and both the moment and derivative orders
are at least the restricted orders.

For a step $s+1\to s$ put $L=L_{s+1}$ and
$j=J_{s+1}$. At a single incoming root the
linear bound including the extracted scalar
is $C_j L^{-w}$ with $w=3$ in even parity
and $w=7/2$ in odd parity. More explicitly,
the one-occurrence proof of Columns §2
through its reduction uses only the output
orders requested here. Restore the lower
moments and derivative orders throughout the
marked calculation, including the derivative
anchor change of degree at most $2(6+1)$.
For the remaining short term use Linear
§§3–4. Two open letters cost $C_j L^{-3}$
and three cost $C_j L^{-9/2}$. A color
singlet with one open adjoint letter must
supply a curvature, of cost $C_j L^{-2}$,
in addition to $C_j L^{-3/2}$. A scalar
after removal of its constant has no
invariant linear term and costs $C_j L^{-4}$.
The flat ends through first differences
and the curl estimate used here are
included in Columns §2. Contracted pairs,
density corrections and forced terms obey
the stronger bounds there with these
orders and the same entry and exit weights.
At each step the upper weights may be
used on both sides before lowering the
output weight. This proves the stated
linear bound without estimating a seventh
derivative of a gauge test.

In the per-anchor norm the linear bound
has the $L^4$ child count. For a total sum
over anchors it does not. Arrange as in
Retained estimates §2 that
$$
             C_j L^{1/2}\le L^{3/5}/2,\qquad
             C_j L\le L^{6/5}/2,\qquad
             C_j L^{-3}\le1/4 .                                    \tag{4}
$$
The nonlinear estimate uses Products (7)
on the evaluated arrays with the same
restriction of orders. Every moved anchor
and every outgoing hit uses the spare cover
and the same or lower powers. For one
specified input type one can sum its cost
over all anchors as in Retained estimates
(3), keeping per-anchor costs for the
other inputs. All other factors are bounded
at fixed degree by fixed products of scale
polynomials $p_s$ in Integration (4). By
that estimate every fixed product at one
step is bounded by $C_\eta a^{-\eta}$ for
each $\eta>0$, uniformly over $t\le s<N$.
We will absorb such factors only on steps
with two or more marked inputs or at the
first step.

**Borel stencils.** Use the first push of
Local (1), on both odd insertions and gauge
singlets, including the combined use with
individual even bilinears at specified sites.
The following details specify its constants
when the first index varies. Include the
complete stencil and every choice window,
even on a branch using fewer arguments. In
the tree slice the non-tree regular arguments
are kept under their hard protectors. Add
them to the held set of November (12.6)
before taking any derivative and use the
joint density in the actual link coordinates.
In the notation of Local §1 change from
$z_e$ to $U_e$ with
$a_e=\log(U_e\bar V_e^{-1})$ and
$z_e=(a_e-\bar a_e)/g_{\rm step}$,
$g_{\rm step}=y^{-1/2}$. The fixed link
value enters the Borel test at every
differentiation. The density acquires
$g_{\rm step}^{-\dim J}\prod_{e\in J}j(a_e)^{-1}$
for the held coordinates $J$, where $j(a_e)$
is the Haar density there. Returning to the
Gaussian coordinates in the integral cancels
this Jacobian. The ratio of the differentiated
to the original density has Gaussian degree at
most twelve by (12.7). Its absolute moments
cost fixed-ratio factors times powers of
$1+b_N+S_N$ and of the joined support size
by Lemma 10.6. The support powers use the
spare exponent. The smooth wider holding
profiles of Local §1 allow differentiation
on a neighborhood of the evaluation point.
Frozen coefficients use only the value bound.
This proves the same estimate at overlapping
stencils, including coincident slots, without
differentiating a frame or a polar decomposition.

For the first step take $Q\ge1$ large enough
for the per-anchor bound $(Q D)^k$ of Local
(1) with incoming numerical size $D$,
or its version with one distinguished
sum over anchors. Include fixed powers for
all needed derivative, slot and position
costs and all one-step nonlinear constants
above. The growth at fixed stencil and
degree satisfies
$$
            \lim_{N\to\infty}\frac{\log Q}{\log(1/a)}=0.            \tag{5}
$$
Indeed $y=x+(11/(3\pi^2))\log(a_0/a)$
and each fixed-ratio constant and exponent
can be delayed as in Integration (3)–(4).
Take the maximum of the costs over steps,
without multiplying through the depth.
For a fixed finite set of stencil sizes
the first-step requirements can be imposed
for all such sizes through the incoming
index, then used at all sufficiently large
cutoffs. This exhausts the fixed stencils.

**Short gauge products.** For the six-times
differentiable averages in (3), use instead
the initial split in Gauge §1 and Widths §2.
Remove the value at identity as a scalar,
use the regular difference on the good support
and its actual value on the failed support.
A stencil of resolution $h$ pulls back to a
fixed number of runs with connecting paths,
of total length at most $C h$ in fine units.
The incident tests give a connected cover
at radius $b_N$ of size at most $C(1+h/b_N)$.
This uses a cover of the paths. A cover filling
a four-dimensional box would be too large.
The derivatives of each product distribute
among its links, with an inverse orientation
using the derivative of inversion. In the
two-moment norm the cost through six derivatives
is bounded by $C(1+h_*)^{18}$, as in Widths.
The powers for the number of possible roots
at one site, all $h^4$ weights and all fixed
stencils can be paid by enlarging $Q$ by
$$
     (1+y)^{C'_j}\exp\{C'_j(1+h_*/b_N)\},\qquad j=J_N .            \tag{6}
$$
Here include all necessary fixed multiples
of $C'_j$ in Integration (3). Formula (5)
persists because $h_*/b_N\le C y/\sqrt{\log y}$
and $C'_j\le(1+\log\log y)^{1/10}$ eventually.
The first element of a failed stencil is
attached to its supplying assigned set.
More precisely merge each selected failed
increment with all intersecting packing entries
and each other selected increment meeting
them, as in Widths §2. Keep all assignments
and good tests of the original terms.
The connected classes recover each choice
once, and each failed class must contain
an original assigned set. Bound the hit
of the new increments at increased radii
by $(1+y)^{-20}$, using (6) with the
needed additional polynomial. The original
packing can use the same hit after retaining
a fraction of the flag gain. At cover $n$
the unrestricted child sums at this hit
are bounded by
$\exp(C(1+b_N)^4 n(1+y)^{-20})\le e^n$,
using a spare cover unit per parent.
Thus the cost with a specified label
has the asserted bound. Undo each auxiliary
radius separately on a coefficient of
several labels. This gives the product
of the bounds $Q a^4$ per occurrence with
(5), including uniformly a sparse choice
of roots. No derivative on a failed
indicator is involved.

## 3. A line completed by two adjoint operations

For one chirality $\sigma$ take the partner
$e'=\bar e J_{\rm spin}$ as in Equation §2.
With the complete-line row $\xi_t$ in the
same paired order the identity there gives
$$
    \|(e\zeta)T\|^2=
      \|T\|\langle\xi_t,\sigma(e\zeta)(e'\zeta)T\rangle .           \tag{7}
$$
The second factor is nonnegative. Indeed
in an orthonormal paired frame containing
the unit version of the row, the sums
omitting and including that line are
$P_0,P_1\ge0$. The squared coefficient norm
graded by occupation of that line is
$(P_0+sP_1)^2$ at strength $s$, and the
two single occupations have equal squared
norm by the paired antiunitary. Wedge
multiplication by the unit row therefore
has squared norm $P_0^2+P_0P_1$. The signed
two-letter reading gives $P_0$. This argument
also holds at $P_0=0$ and by scaling at
arbitrary row norm. It uses real spin-blind
substitutions on every history.

For $f=F C^{-1}$ and $f'=\bar f J_{\rm spin}$
use Adjoint pair (1). Moving both operations
back to the microscopic end gives
$\sigma(f'X^\dagger)(fX^\dagger)$ in that
order before substitution. They are right
multiplications, hence the reversed order,
and are of the same charge. Neither a single
operation nor their pair permits an extracted
scalar by odd parity and charge two modulo
four. The actual gauge argument stays in
each coefficient $f$ at the initial step.
The leftmost raw list now uses the two
adjoint letters. This interchanges creation
and removal with the fixed spin rotation.
Use the corresponding ordered contraction
on the subsequent lists, as in Adjoint
pair §2. The slot estimate and the held
stencil argument of §2 above still apply.

The single and double directions have
numerical site costs bounded by $C a^{3/2}$
per letter before the polynomial envelope.
For $p=1,2$ let $D_p(r)$ sum the per-anchor
norms at degree $p$ after $r$ integrations.
At these two degrees
$$
       D_p(r)\le Q^{2p-1}a^{3p/2}
                       M_{N-r,N}^{3p/5}
                     \qquad(1\le r\le N-t).                        \tag{8}
$$
At the first step use the distinguished
Borel estimate, increasing $Q$ by a fixed
power. At a later step use (4), with the
odd bound for $p=1$ and the even one for
$p=2$. This uses at most half of the
next envelope. Only degree two has a
nonlinear term, bounded by $C p_s D_1(r-1)^2$
for a scale polynomial, where $s=N-r$.
One spare $Q$ pays this term on every step
by choosing $Q\ge 2C\max_s p_s$.
At the stop use $M_{t,N}=a_t/a$.
The remaining paired coefficient has
one double or two single increments.
Sum their anchors at cost $V_t+V_t^2$.
By Retained estimates §4, with
$\|\xi_t\|=2^{3V_t}$, its integral in
vacuum units is bounded by
$C_{t,d}Q^3 a^{9/5}$. Cauchy–Schwarz
in (7) and $\int d|\rho_t|\le C_{t,d}$
therefore give $C_{t,d}Q^{3/2}a^{9/10}$
for (1). Use (5) and sum the two
chiralities. A separate small norm
for the row $e$ itself has not been used.

## 4. Ordinary rows with unsummed coordinates

Use Retained (2) with the $l+j'$ rows and
all output arguments. Each assigned local
row supplies two summed odd directions in
its paired factor, the original and the
paired partner. Each assigned fixed
coordinate is bounded there by the
corresponding signed color sum, by pointwise
positivity of full-line readings. The
inequality is used after the other local
rows have been selected as rows. One must
keep their position sums intact.

Give the odd directions radius $a^{-2/5}$
and the site bilinears radius $1/Q_0$,
where $Q_0$ will be a fixed power of $Q$
times a constant for the fixed degree.
Use the recursions of Hybrid §1. With
the fixed coordinates absent, after $r$
steps the per-anchor nonempty cost $D_r$
and the part $B_r$ of degree at least
two, the latter including newly extracted
scalars, satisfy
$$
 D_r\le Q a^{21/10} M_{N-r,N}^{6/5},\qquad
 B_r\le Q^3 a^{21/5} M_{N-r,N}^{12/5}.                              \tag{9}
$$
The first step follows by §2 because
$5/2-2/5=21/10$. The first bound includes
the higher degrees, at any fixed order
by increasing $Q$ and then taking $N$
large. The subsequent linear factor is
at most $L^{6/5}/2$, and the nonlinear
sum in each bound is at most
$C p_s D_{r-1}^2$ since
$D_{r-1}\le C_t Q a^{9/10}$.
Absorb it into half the new bound in
each case by (5) and the spare $Q$ in
the second inequality. There is no
linear scalar by parity. The sum of
all the new scalar costs is bounded by
$$
 Q^3 d^4 a^{1/5}
     \sum_{\substack{1\le r\le N-t\\\mathrm{steps}}}
                    M_{N-r,N}^{-8/5}
           \le Q^3 d^4 a^{1/5}/(3^{8/5}-1) .
$$
Here the root count at that step is
$(d/a)^4 M_{N-r,N}^{-4}$.

For terms carrying at least one fixed
coordinate use $A_r$ of Hybrid §1, the
total cost summed over anchors with that
property, also counting the new scalar.
By the distinguished first-step bound
$A_1\le Q'/Q_0$ for a fixed power $Q'$
of $Q$ after including fixed label counts
and taking $Q_0$ large enough. For later
steps root at a term carrying a fixed
coordinate and apply the total-sum
version of (4). The remaining terms can
use their per-anchor norms, bounded by
$D_{r-1}+A_{r-1}$. Thus
$$
 A_r\le\big(1/4+C p_s(D_{r-1}+A_{r-1})\big)A_{r-1}
                               \le A_{r-1}/2
$$
by taking $Q_0\ge 8 C Q'\max_s p_s$
and increasing it for the first step.
This choice satisfies (5) as well.

At $t$ sum the remaining increments
without fixed coordinates using $V_t$.
By (9), the summed scalar bound and the
bound on $\sum_r A_r$, the full marked
cost at those radii is bounded at fixed
$t,d$. Evaluate with the complete-line
row. Removing the radii in the two
paired factors and taking the square
roots costs $a^{2l/5}Q_0^{j'/2}$. The
number of assignments is at most
$2^{l+j'}$. This gives (2) for every
fixed $\eta>0$, including $l=0$.

## 5. Actual gauge means

Use two separate commuting square-zero
labels for $Y_0$ and its conjugate.
At degrees $p=1,2$ the per-anchor costs
after step $r$, including newly extracted
scalars, obey
$$
            Q^{2p-1}a^{4p}M_{N-r,N}^{6p/5}.                         \tag{10}
$$
Indeed use §2, including the constant at
identity before the first step if split
off, and then (4) for both degrees. Terms
that are already numbers stay outside
the next step. The product of first
increments is paid by the spare $Q$ just
as in (8). At the microscopic end a
constant linear term is at most $C Q a^4$
per root. The total newly extracted mixed
scalar is at most
$C Q^3 d^4 a^4/(3^{8/5}-1)$ and the
linear scalar is bounded by $C Q d^4$,
by the same root count as in §4.

Now evaluate one label at the empty
coordinate. The actual vacuum mean
minus the accumulated scalar equals
the reading of the remaining increment
and has modulus at most
$C_{t,d}Q a^{14/5}$ by (10) at $t$.
Multiply the two-label exponential by
the negative-mean exponent for both
labels and evaluate by $\xi_t$.
Its mixed coefficient is precisely
$\int |Y_0-m|^2\,d|\rho_t|$ by
Variation (2). The terms are the
extracted mixed scalar, the product
of two linear scalar differences,
one of those differences times a
remaining increment, the remaining
mixed increment and the product of
two single increments. Their total
absolute cost is at most
$$
                C_{t,d}Q^3(a^4+a^{28/5}).
$$
This proves (3) by (5). The argument
is valid for repeated stencils and
overlapping supports. It uses the
unmarked mean in the original law,
which may depend on the cutoff,
period and the given profiles.

Equations (1) and (2) concern the
complete output coefficients. In (3)
the norm of the unmarked output is
taken on each history before integrating.
These estimates alone impose no equation
identity on an independently fitted
renormalized current.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
