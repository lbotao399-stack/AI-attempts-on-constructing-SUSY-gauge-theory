# Physical insertions in the same two integrations

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15. Li Botao, operator. OpenAI Codex GPT-6 /root,
24 December 2026 UTC. Use [scales (1)–(6)](overlap_full_activities_scales_dec24.md)
and [the actual matching](overlap_full_activities_operators_dec24.md)
through **033109d517dc32937917c8d3d35ec6fb6068af80**.
We retain the exact values on every gauge array and $0\le m\le1$.
Use the [domain norm (1)](overlap_full_activities_domain_dec24.md)
also for additional tagged terms. An even scalar tag can be
treated by its ordinary power series with the absolute sum
at its radius. Odd tags are exterior and independent.

## 1. A source budget independent of the period

Use the same integer $P$, field radii and gauge derivative
radii as in scales. Before either integration one may multiply
the complete incoming density by
$$
          \exp\left(\sum_{X\ \mathrm{local\ terms}} B_X\right)
$$
where each $B_X$ contains a source and has even total parity.
Allow monomials of any field degree. Include the original
local gauge dependence, slot positions, tag radii and derivatives
in each norm. It suffices that
$$
 \boxed{\displaystyle
    \sup_x\sum_{\substack{X\ni x\\\mathrm{local\ terms}}}
          e^{s_{\rm test}D_0 |X|}\|B_X\|\le P^{-110}.}              \tag{1}
$$
Use $s_{\rm test},D_0$ of the integration about to be made.
This budget is **additional** to all the original independent
fine tags of radius $P^{-240}$. The same inequality is
available for marks inserted at the intermediate width three.
For instance the full independent linear tags there cost
$12 P^{-240}P^{60} e^{s_{\rm test}D_0}$ per site.

For the proof add the terms $e^{B_X}-1$ to
[join §2](overlap_full_activities_join_dec24.md) before
selecting the Wick edges. These choices need not be
disjoint from the old incoming family or from one another.
A repeated field slot in their combined word gives zero
before integration. Thus each surviving slot has its unique
occurrence, and join (1)–(2) applies to the same edge
lists, including edges between different new marks.
Each new term has no omissions and calls for no mandatory
factor. Enlarge its support by the same substitution rule
as for an incoming label. A root has at most $D_0$ old
choices by [integral §3](overlap_full_activities_integral_dec24.md).
The optional sum increases by at most
$2D_0 P^{-110}\le2P^{-109}$, since the norm of each
exponential deviation is at most twice the exponent norm.
For a countable family pass from finite lists by absolute
convergence. Auxiliary tags on distinct factors can be
identified after the sum, by the triangle inequality for
coefficients with the prescribed radii.
All incidence decisions for the original omissions and
thresholds are unchanged. The single derivative factor
two in integral §4 still suffices, since the marked
terms use the incoming derivative norm.
These additions fit the slack of scales §2 in **both**
lines. For example in the first line the enlarged bound
for the original and new incoming primitives before the
derivative factor is at most
$24eP^{-111}+2P^{-109}$. In the second it is at most
$P^{-29}/4+2P^{-109}$. The output remains (6) there.
In particular a small per-coordinate radius on the full
intermediate source list does not require sending the
original tag radius to zero with the period.

At the last level a source can be read as a coefficient
of the complete output. For products one can also multiply
by the same kind of exponential there. To see explicitly
the latter convention, use $s_{\rm out}$ in place of
$s_{\rm test}D_0$ in (1) with the margin $u$ added, and
group the old labels with the new deviations by intersection.
The old labels have disjointness among themselves only.
Their bound is $u/4$ at exponent $s_{\rm out}+u$.
With the extra $2P^{-110}$ the sum is at most $u/2$.
Root a tree at each incident choice. A child sum at most
$u$ costs $e^{u|X|}$ per parent, so the new root sum at
$s_{\rm out}$ is at most $u/2$. This last reading needs
no further input admission.

## 2. Physical powers and local jets

Write $h=1,3,9$ for a width, $Q_1=1$, $\chi_1=\lambda$
with width subscripts, and $f_h$ for a physical test
on its sites. The [original unit conventions (1)](overlap_joint_kernel_dec24.md)
use precisely
$$
 \begin{aligned}
        &(ah)^{5/2} f_h^T\chi_h,\qquad
          (ah)^{3/2} h^{1/2} f_h^T Q_h D_m\lambda ,\\
        &F_h=(ah)^{3/2} h^{1/2} f_h^T Q_h,\qquad
          -\tfrac12\xi^T F D_m C^{-1} F^T \xi
 \end{aligned}                                                       \tag{2}
$$
where $F$ stacks the equation rows $F_h$ (or sums on a tag)
and $\xi$ lists the corresponding odd tags. Use
[the clover current](overlap_current_flow_residue_dec24.md)
with its original multiplier $a^{1/2}/g$ and spin matrices,
and physical smearing $a^4$ for dimensionless bounded
gauge readings. All equation rows and their subtraction
are supplied at the original level. A coarse gauge function
in a fine insertion is pulled back by the straight words.
No renormalization of the field or coupling occurs.

For these fixed widths choose any finite list of local
stencils with bounded ordered derivative sums through $k$
at fixed positive radius, including the original
$D_m$ as a matrix series as in [lift §2](overlap_full_activities_lift_dec24.md).
Allow translated copies at every site. Bound the sum of
radii times absolute test values at each site by $R_f$,
independently for each type. This includes bounded compact
physical profiles with arbitrarily many independent tags
of bounded total radius. The following bound holds for the
left side of (1) contributed by (2), the current and the
indicated gauge readings:
$$
   C_P\left[(a^{5/2}+a^{3/2}+a^{1/2}/g+a^4)R_f
                                      +a^3 R_f^2\right].             \tag{3}
$$
Indeed a fixed $Q_h$ row costs at most $h^2$ in the
block row sum and has finite range. Root each stencil at
a slot, an edge or a site of a matrix label and sum free
ends by the row and column estimates of domain §1.
The support exponent needed at the bare level can be
taken below the fixed matrix exponent by increasing $J$
in scales §1. The charge has norm one. The two ends
of the last term of (2) contribute two test factors.
For a clover each leaf is a fixed plaquette word, so
its real derivatives are bounded in the same norm.
Include the fixed field radius per slot in $C_P$.
This proves (3) and specifies a choice of constant by
products and sums of the indicated fixed stencil norms.
The right side is less than $P^{-110}$ for sufficiently
large $\beta$ at any fixed $R_f$, since $1/g=\sqrt\beta/2$.
In particular the physical current fits the local input
at its actual power. Its sum over a physical box is a
different test.

All additional local words, including derivative, gauge
and coincident composite insertions, can use (1) directly.
For a term family of norm $L$ at unit tag radius, one
species with a linear tag suffices at radius
$P^{-110}/\max(1,L)$ in the absence of other new sources.
If $L$ has a negative power of the spacing this estimate
keeps the loss. A general ordered test at finite cutoff
is read by multilinearity, with its full norm cost. A
merely bounded gauge multiplier may be applied to the
integral before pushforward in a variation bound, without
asserting estimates on derivatives of that multiplier.

## 3. Exact gauge and axial laws

All original measures and changes of frame are equivariant.
An adjoint rotation is real orthogonal with determinant one.
The source and field endpoints rotate contragrediently,
and every internal rotation cancels in the actual paths.
The straight products therefore obey the ordinary link law
and the spin cut has its original winding sign. In particular
the nonroot integrations for a noninvariant source do not
turn it into a source in a gauge-fixed frame.

Here is the local infinitesimal identity including
intermediate insertions. For a real function $w$ on fine
sites put $B=w\Gamma(1-D)$, $A=CD_m$ and
$Y_h=h^{-1/2}Q_h B\lambda$. The variables in a product
$O$ are the actual ordered fields, with any fixed gauge
and tag dependence. Use left derivatives and the sum of
their canonical pairings with the vector coefficients
on the left. Let $\rho_b[O]$ be the complete integral
through width $b$ with the final field **not** integrated,
including any dependence of $O$ on it. The density inside
these brackets is the source-free microscopic density times
the normalized kernels. Include **every** tagging factor,
including $\exp(\eta^T\lambda)$, in $O$. Then
$$
 \boxed{\displaystyle
   \partial_{(\chi_b)^i}\rho_b[Y_b^i O]
    =\rho_b\!\left[
       \left(\operatorname{Tr}B
           -\tfrac12\lambda^T(B^TA+AB)\lambda\right)O
       -\sum_{\substack{h\le b\\\mathrm{ternary\ widths}}}
                            Y_h^j\partial_{(\chi_h)^j}O
                \right].}                                          \tag{4}
$$
Indeed the derivative of each kernel in the joint
direction on the two adjacent fields is zero since
$Y_{3h}=Q'Y_h/\sqrt3$ for the next average $Q'$.
The divergences at all earlier fields integrate to zero.
Only $Y_1$ contributes a diagonal trace.
The negative sign in front of the field variation is the
left product rule across the odd $Y_h$. The bilinear comes
from the same rule and skew symmetrization. For $w=1$
the two insertions are precisely
$$
     \operatorname{index}D,\qquad
            m\lambda^TC(1-D)\Gamma(1-D)\lambda
$$
by [exact blocking §4](uv20_exact_blocking.md).
At fixed width each coefficient of $w$ in (4) is a sum
of local terms with finite rooted norm, using the diagonal
trace, matrix products and $Q_h$ as in (3).
The variation of a tagged word is obtained by replacing
one of its field slots by the corresponding $Y_h$.
For insertions involving earlier fields one may keep
the original fine endpoints and their later tag marks
separately and contract them after integration. The
replacement on a fixed monomial costs its number of slots
times the absolute row norm of the replacement, with
the appropriate radii. A source for each local insertion
in the fine list fits (1) at a sufficiently small fixed
radius. Joint coefficients can equivalently be read with
one extra independent source and differentiated there.
No coarse Dirac operator is substituted into $B$.

For the finite transformation at $m=0$ use
[the doubled identity](onsite_axial_sources.md),
blob **39d638ac8608e7137b3beb9999f097246f63d3ce**.
Integrate the retained fields with all their independent
left sources. Before gauge averaging, subtract the half
quadratic in these sources with blocks
$$
    \frac{1+\min(h,h')^{-1}}2
       \sqrt{\frac{\min(h,h')}{\max(h,h')}}\,
                           C_h^{-1} Q_h Q_{h'}^T .                  \tag{5}
$$
The contribution of the common fine contact has scalar
$(hh')^{-1/2}$, and the remaining scalar comes from the
shared kernel noises by [the axial contact formula](axial_block_contacts.md),
blob **d97abd3a43fae742822a99c16b7a22fc9635b568**.
They add to (5). These are finite path kernels at the
two steps. With independent source radii $P^{-240}$ their
quadratics cost at most $C P^{-480}$ in (1) after pullback.
For an ordinary physical tag multiply on its end by
$(ah)^{5/2} f_h^T$. Rotate the independent coordinate sources before smearing
or extracting any insertion. Under source rotation by
$(e^{\mathrm i\alpha\Gamma})^T$ the subtracted polynomial
at each field acquires $e^{\mathrm i\alpha\operatorname{index}D}$.
At $\alpha=\pi/2$ this is one on the untwisted regulator
by the [non-Abelian index theorem](nonabelian_center_index.md),
blob **2d17682fdcb527df320e3797973cdd1b4a13802c**.
Multiplication by the opposite contact exponential restores
the raw polynomial. These identities at all source orders
also determine the unintegrated density, by the nonsingular
finite Berezin transform on the last field. All transport
in (5) stays inside the gauge integral. No vacuum or
conditional Pfaffian has been canceled.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
