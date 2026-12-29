# Independent sharp masks in the first six-slot case

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

## 1. Result on the original measure

Keep all hypotheses, choices and notation of [Marked §1](marked.md).
For the ordinary centered coefficients use the rows of the original
$B=B_{s,N}$, comparison $T$ and $F=B-T$ in
[Edges §1](../overlap_adjoint_20261205/overlap_window_edges_dec28.md).
Allow bounded combinations at this fixed output, including ones
depending measurably on the common history. Split each row into
chiralities. Write $W$ for the **whole** centered scalar coefficient
on the displayed ordered list $r_1,\ldots,r_{2n}$. In particular
every fermion spectator is displayed and counted. For a set of
height tuples $\mathcal A$ define
$$
       V(\mathcal A)=\sum_{\mathbf c\in\mathcal A}
          |W(r_1 E_{c_1},\ldots,r_{2n} E_{c_{2n}})|.
$$
Use the entire projection at each actual singular height $c$,
including zero. We give upper bounds for $[V]$, so also for
the difference from replacing any rows of $B$ by $T$ on the
indicated tuples. Absolute values precede integration. The results
hold under arbitrary joint masks of modulus at most one and
aggregation into bins. They apply at the physical threshold
$c=a B_{\rm phys}$, also on either side of it. They need no
lower height bound or spectral gap to the unused modes.

Call a height selected for $j$ if $d_c^{(j)}\ge\eta$ in
[Cores §2](cores.md), with $0<\eta\le1$ and $1/\eta\le P_N$.
This is a function of an entire projection, including all its
multiplicities. Repeated occurrences count separately below.

**Theorem.** The following bounds hold on the original measure
with one vacuum division.

| Displayed slots | Tuples retained | Bound on $[V]$ |
|---|---|---|
| 2 or 4 | Some participating height selected for $j=1$ | $P_N a^{1/16}$ |
| 6 | Some participating height selected for $j=2$ | $P_N a^{1/8}$ |
| 8 | Zero participates and is selected for $j=2$, or at least two **positive pairs** have selected heights for $j=2$ | $P_N a^{1/4}$ |

A positive pair here counts half the number of slots of a given
positive height in a nonzero coefficient. It does not specify
individual Wick partners. For example a height supplying four
slots counts twice. The first row concerns absolute size on
this event. The actual replacement error for at most four
slots is already known without the event from
[Four §§1–4](../mass_gap_d01_four_slot_original_probe_mask_error_dec29/D01-original-four-ordinary-slot-independent-row-mask-error-with-only-existing-Probe-dec29.md).

In particular take six slots and require a unit vector of either
sign, formed from the **participating heights** in a low window,
to obey Cores (1) and one of its two spatial tests. Suppose that
some opposite spinor obeys the same bounds at this center, possibly
from an entirely different part of that low window. By Cores (2)–(3)
one may take $\eta=1/24$ for all sufficiently large $N$.
The six-slot bound then applies. This includes linear combinations
that concentrate even though the eigenvectors chosen in some
diagonalization do not concentrate. There is no assumption about
the spatial size of the rest of each eigenspace. Arbitrarily many
other heights may be present.

## 2. The original positive moments, with one site weight

We use the native line expansion of
[Mass §§1–2](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-actual-low-mass-native-donor-and-weighted-moment-obstruction-dec29.md)
in $q$ units. At each positive height $c<1$ choose matched
quaternionic lines of the two chiralities, of common count $l_c$,
and put
$$
             s_c=q\,\sqrt{1-c^2}/c .
$$
Height one contributes no positive contraction. At zero let
$k$ count **all** quaternionic kernel lines, both signs combined.
It is even by the index multiple of four on the original
trivial-center collar, as in Four §3. No equality of the two
kernel ranks is assumed. Let $p_*$ be the positive coefficient
saturating the kernel in its orthonormal native frame with no
positive lines. In particular $p_*=p_0$ when $k=0$.

For nonnegative integer occupancies $u_c\le l_c$ put
$$
       M(u)=p_* q^k\prod_{c>0} s_c^{2u_c},\qquad
       D(u)=k+2\sum_c u_c .
$$
Products omit absent heights. When $D(u)>0$ let $J(u)$ consist of
the positive heights with $u_c>0$, together with zero when $k>0$.
For each $j$ the following bound holds **simultaneously** on a
draw for fixed $d\ge1$:
$$
 \sum_{u:D(u)=d} M(u)\sum_{c\in J(u)}d_c^{(j)}
     \le C_d q^d\sum_{\mathbf e} H_j(x(e_1)) P(\mathbf e).          \tag{1}
$$
This avoids a rank or height count even after integration.

Indeed keep the first ordinary complete line at a site and sum
all others globally. As in
[Marginal §2](../mass_gap_d01_mixed_geometry_unbalanced_power_ultrasoft_dec29/d01-actual-strong-bare-flag-action-site-marginal-dec29.md)
each unrestricted summed pair is the canonical signed symplectic
form on its chirality. Rotate these sums to a matched spectral
basis. Choose any native subset giving $M(u)$, including every
kernel line. Omit one of its complete lines and supply the
remaining $d-1$ as exact native lines. The first site pair must
supply the missing line. If the omitted line is a kernel line,
the compulsory top forces it. For a positive line the exact
opposite partner is present, and all other partners are fixed.
The factor is the determinant of the paired two-by-two
projection, equal to the squared projection norm of the first
row. Summing the site lines against $H_j$ gives the half-trace
of that line against $H_j$, since the second spin choice is
its partner.

For every occupied height, sum over every possible omitted line
of that height, choosing the other lines to complete the given
occupancies. Such a choice exists for every omitted line by
$1\le u_c\le l_c$. There is no multiplicity charge from a
large tie. In the list of remaining lines an unmatched
positive direction determines its missing line uniquely.
If the remaining positive lines are matched, the missing
kernel line is unique instead. Thus the selected lists are
distinct up to the harmless fixed ordering count. Positivity
of the original complete-pair coefficients gives (1). This
argument works also when the kernel and positive heights
are both used. All sums on the left are basis independent.
In particular there is no need for a measurable choice of
the preliminary line frames.

By (1) and Marked (1),
$$
 \left[\sum_{\substack{D(u)=d\\J(u)\ {\rm meets\ the}\
                              j{\rm\ selection}}} M(u)\right]
       \le C_d\eta^{-1} P_N a^{b_j^*-d}.                           \tag{2}
$$
The notation includes all rank strata with the given degree.
The corresponding unweighted sum is bounded by $P_N a^{-d}$
by choosing native lines in **all** positions and using the
unmarked bound. We next avoid this latter loss for degree two.

## 3. Counting each whole height just once

For the given displayed list set
$$
         A_c=q^{-1}\sum_i \|r_i E_c\|^2,\qquad \sum_c A_c\le P_N .
$$
The bound follows from Interval (2). It holds without projecting
to individual lines. A second estimate for the same list is
$$
 \left[1_{k=0}\sum_{c>0}p_0 s_c^2 A_c
                      +1_{k=2}p_* q^2 A_0\right]\le P_N .          \tag{3}
$$
At $k=0$, the first sum is exactly
$q p_0\sum_i\|r_i K\|^2$ for the centered positive inverse $K$.
For a single row this is $q$ times its complete pair with one
additional opposite microscopic line summed, by the native
expansion. At $k=2$ the two complete pairs must fill the kernel,
giving $q p_*\|r_i E_0\|^2$ after summing both choices of the
additional chirality. This also holds when the zero lines
have different signs. Apply
[Probe (1)](../overlap_adjoint_20261205/overlap_window_probe_dec28.md)
using the retained complete-line sum for $B$ and the discrepancy
bound for $F$. As in Four §1, $T=B-F$ follows by the inequality
for squared norms. Bounded combinations cost the trace bound
on the fixed roster. The larger source sums are pointwise
nonnegative before integration.

In a nonzero fully projected term exactly $2k$ slots supply the
kernel and each positive height has $m_c$ slots on **each**
chirality. Thus
$$
       k+\sum_c m_c=n,\qquad 0\le m_c\le2l_c .
$$
Indeed the actual centered word factors at the whole heights
by Edges §1. Within a positive height it is a determinant on
the displayed rows against the unitary mixed pairing times
$(s_c/q)^{m_c}$. A dimension excess kills the entire determinant.
The kernel gives its alternating top. Exterior Cauchy or
Hadamard applied separately on both sides gives
$$
 |W(\mathbf c)|\le
     C_n\, p_* q^k\, A_0^k\prod_c s_c^{m_c} A_c^{m_c}.              \tag{4}
$$
Here and below omit $A_0^k$ when $k=0$. The dimensions are
checked **before** taking absolute values. Splitting a Wick
term separately could violate the dimension restriction.

Split each $m_c=u_c+v_c$ so $0\le u_c,v_c\le l_c$. Then (4) is
$$
            C_n\,\sqrt{M(u)M(v)}\,
                    W_A(\mathbf c),\qquad
          W_A(\mathbf c)=A_0^k\prod_c A_c^{m_c}.
$$
The weight sum over tuples is at most $C_n(1+\sum_c A_c)^n$.
To see this, first fix the labeled kernel set and a pairing
between the two positive lists respecting equal heights. There
are boundedly many choices at fixed $n$. Summing the height
of each pair independently gives the bound. No cost depends on
the number of distinct singular values. Overcounting assignments
here majorizes a positive envelope of whole coefficients.

Apply Cauchy jointly to the sum over tuples and the original
measure. For the first factor we need
$[\sum_{\mathbf c} W_A(\mathbf c) M(u)]$ and for the second
the analogous expression for $v$. If $J(u)$ meets the selection,
(2) gives $P_N a^{b_j^*-D(u)}$ at fixed $D(u)$. Indeed for
a fixed $u$ the total weight of all tuples giving it is at most
the whole weight sum. If $D(v)=2$ and no selection is imposed
on that factor, it costs only $P_N$ by (3). For $k=0$ keep one
$A_c$ at the positive height of $v$ and sum the other pair
labels freely. For $k=2$ keep one $A_0$ from the compulsory
factor. If $D(v)=0$, use $[p_0]=1$. These arguments allow the
split to depend on the tuple and on the draw.

## 4. Choosing the split

* For two slots use degrees $(2,0)$. For four use $(2,2)$.
  Put one selected positive occurrence in the first factor
  whenever it is needed. For $k=2$ the zero height is present
  in both. A positive height used twice can be split equally.
  Apply (2) for $j=1$ to the first, and (3) or the vacuum
  estimate to the other. The resulting exponent is
  $(17/8-2)/2=1/16$.
* For six use degrees $(4,2)$. With $k=2$ the single positive
  pair goes into the first, which also contains the full kernel.
  With $k=0$ put two positive occurrences in the first, including
  one selected occurrence. If an occupied height has $m_c=2$
  but $l_c=1$, put one in each factor. This still leaves room
  for the third occurrence in the first factor. If all three
  are equal, $l_c\ge2$ and the split $2+1$ works. These exhaust
  the restrictions. Use (2) for $j=2$ and (3). The exponent
  is $(17/4-4)/2=1/8$.
* For eight use degrees $(4,4)$. When $k=4$ both factors consist
  of the kernel. When $k=2$ put one positive occurrence in
  each. With $k=0$ first split every even multiplicity equally
  and each odd one as equally as possible. Distribute the
  leftover singletons equally between factors. If a selected
  height had multiplicity at least two, each already has one.
  Otherwise give one of the selected singletons to each.
  The constraint $m_c\le2l_c$ ensures both parts fit. Under
  the stated test both factors meet the selection. Twice (2)
  for $j=2$ gives exponent $17/4-4=1/4$.

This proves the theorem. More generally the same calculation
works at fixed degree for any two admissible splits with enough
energy at the touched heights. In (2) a fixed group threshold
$S$ can be used with any $b^*<(15/16)3S/\pi^2$. Each such
factor contributes $(b^*-D(u))/2$ to the final exponent.
This is an estimate on specified portions of the variation.

## 5. Limits of the conclusion

The signs of the whole coefficient, including the single
source-to-field conversion, are unchanged. A raw unit contact
has summed absolute height cost at most $\|r_i\|\,\|r_j\|$
by Edges (1) and orthogonality. One can use the theorem on
the remaining centered word when its **own** heights pass the
test, and sum such contact factors afterwards. A height which
occurs only in a removed contact does not select a centered
height. Other fixed delayed coefficients and bounded graph
tests multiply the estimate in the original order of choices.
A finite family at fixed delay can absorb its fixed costs
before the next diagonal step.

The bounds require neither a small kernel nor a rank hypothesis
on a larger window. An oversized compulsory top simply gives a
zero coefficient. They give no smallness on the complementary
tuples. In particular they leave open the general six-slot
comparison, larger composites, and the sharp comparison with
an uncounted retained exterior roster. No grade change follows.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
